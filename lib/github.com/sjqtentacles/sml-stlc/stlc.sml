(* stlc.sml — simply-typed lambda calculus with a Curry-Howard bridge.

   Two type engines (bidirectional `infer` and constraint-based `inferW`) and
   two normalizers (small-step `normSmall` and NbE `normNbE`) that cross-check
   one another, plus an elaboration of the {Arr,Prod,Unit} fragment to
   sml-proof natural-deduction derivations.  Pure and deterministic. *)

structure Stlc :> STLC =
struct
  datatype ty =
      TVar of string
    | Base of string
    | Unit
    | Arr  of ty * ty
    | Prod of ty * ty
    | Sum  of ty * ty

  datatype term =
      V    of string
    | Lam  of string * ty * term
    | App  of term * term
    | TT
    | Pair of term * term
    | Fst  of term
    | Snd  of term
    | Inl  of term * ty
    | Inr  of ty * term
    | Case of term * string * term * string * term

  exception Type of string
  exception Parse of string
  exception Disagree of string
  exception BridgeScope of string
  exception Diverge

  type ctx = (string * ty) list
  type prop = Logic.prop

  (* ------------------------------------------------------------------ printing *)
  fun tyToString (TVar a)      = a
    | tyToString (Base b)      = b
    | tyToString Unit          = "unit"
    | tyToString (Arr (a, b))  = "(" ^ tyToString a ^ " -> " ^ tyToString b ^ ")"
    | tyToString (Prod (a, b)) = "(" ^ tyToString a ^ " * " ^ tyToString b ^ ")"
    | tyToString (Sum (a, b))  = "(" ^ tyToString a ^ " + " ^ tyToString b ^ ")"

  fun termToString (V x) = x
    | termToString (Lam (x, t, b)) =
        "(\\" ^ x ^ ":" ^ tyToString t ^ ". " ^ termToString b ^ ")"
    | termToString (App (f, a)) =
        "(" ^ termToString f ^ " " ^ termToString a ^ ")"
    | termToString TT = "()"
    | termToString (Pair (a, b)) =
        "<" ^ termToString a ^ ", " ^ termToString b ^ ">"
    | termToString (Fst e) = "(fst " ^ termToString e ^ ")"
    | termToString (Snd e) = "(snd " ^ termToString e ^ ")"
    | termToString (Inl (e, t)) =
        "(inl " ^ termToString e ^ " : " ^ tyToString t ^ ")"
    | termToString (Inr (t, e)) =
        "(inr " ^ tyToString t ^ " : " ^ termToString e ^ ")"
    | termToString (Case (e, x, l, y, r)) =
        "(case " ^ termToString e ^ " of inl " ^ x ^ " => " ^ termToString l
        ^ " | inr " ^ y ^ " => " ^ termToString r ^ ")"

  (* ------------------------------------------------------------------ tyEq *)
  fun tyEq (TVar a) (TVar b)             = a = b
    | tyEq (Base a) (Base b)             = a = b
    | tyEq Unit Unit                     = true
    | tyEq (Arr (a1, a2)) (Arr (b1, b2)) = tyEq a1 b1 andalso tyEq a2 b2
    | tyEq (Prod (a1, a2)) (Prod (b1, b2)) = tyEq a1 b1 andalso tyEq a2 b2
    | tyEq (Sum (a1, a2)) (Sum (b1, b2)) = tyEq a1 b1 andalso tyEq a2 b2
    | tyEq _ _                           = false

  (* ------------------------------------------------------------------ termEq (alpha)
     Compare under consistent renaming via paired binder environments mapping
     each side's bound names to a shared binding level. *)
  local
    fun look [] _ = NONE
      | look ((k, v) :: r) x = if k = x then SOME v else look r x
    fun aeq env1 env2 (V x) (V y) =
          (case (look env1 x, look env2 y) of
               (SOME i, SOME j) => i = j
             | (NONE, NONE) => x = y
             | _ => false)
      | aeq env1 env2 (Lam (x, tx, bx)) (Lam (y, ty, by)) =
          tyEq tx ty
          andalso
          let val lvl = length env1
          in aeq ((x, lvl) :: env1) ((y, lvl) :: env2) bx by end
      | aeq env1 env2 (App (f1, a1)) (App (f2, a2)) =
          aeq env1 env2 f1 f2 andalso aeq env1 env2 a1 a2
      | aeq _ _ TT TT = true
      | aeq env1 env2 (Pair (a1, b1)) (Pair (a2, b2)) =
          aeq env1 env2 a1 a2 andalso aeq env1 env2 b1 b2
      | aeq env1 env2 (Fst e1) (Fst e2) = aeq env1 env2 e1 e2
      | aeq env1 env2 (Snd e1) (Snd e2) = aeq env1 env2 e1 e2
      | aeq env1 env2 (Inl (e1, t1)) (Inl (e2, t2)) =
          tyEq t1 t2 andalso aeq env1 env2 e1 e2
      | aeq env1 env2 (Inr (t1, e1)) (Inr (t2, e2)) =
          tyEq t1 t2 andalso aeq env1 env2 e1 e2
      | aeq env1 env2 (Case (e1, x1, l1, y1, r1)) (Case (e2, x2, l2, y2, r2)) =
          aeq env1 env2 e1 e2
          andalso
          (let val lvl = length env1
           in aeq ((x1, lvl) :: env1) ((x2, lvl) :: env2) l1 l2 end)
          andalso
          (let val lvl = length env1
           in aeq ((y1, lvl) :: env1) ((y2, lvl) :: env2) r1 r2 end)
      | aeq _ _ _ _ = false
  in
    fun termEq a b = aeq [] [] a b
  end

  (* ------------------------------------------------------------------ freeVars *)
  local
    fun ins (x, []) = [x]
      | ins (x, y :: ys) =
          (case String.compare (x, y) of
               LESS    => x :: y :: ys
             | EQUAL   => y :: ys
             | GREATER => y :: ins (x, ys))
    fun union (xs, ys) = List.foldl ins ys xs
    fun remove (x, xs) = List.filter (fn y => y <> x) xs
    fun fv (V x) = [x]
      | fv (Lam (x, _, b)) = remove (x, fv b)
      | fv (App (f, a)) = union (fv f, fv a)
      | fv TT = []
      | fv (Pair (a, b)) = union (fv a, fv b)
      | fv (Fst e) = fv e
      | fv (Snd e) = fv e
      | fv (Inl (e, _)) = fv e
      | fv (Inr (_, e)) = fv e
      | fv (Case (e, x, l, y, r)) =
          union (fv e, union (remove (x, fv l), remove (y, fv r)))
  in
    fun freeVars t = fv t
  end

  (* ------------------------------------------------------------------ Engine A: bidirectional *)
  local
    fun lookup [] _ = NONE
      | lookup ((k, v) :: r) x = if k = x then SOME v else lookup r x
  in
    fun infer ctx (V x) = lookup ctx x
      | infer ctx (Lam (x, t, b)) =
          (case infer ((x, t) :: ctx) b of
               SOME tb => SOME (Arr (t, tb))
             | NONE => NONE)
      | infer ctx (App (f, a)) =
          (case infer ctx f of
               SOME (Arr (t1, t2)) =>
                 (case infer ctx a of
                      SOME ta => if tyEq ta t1 then SOME t2 else NONE
                    | NONE => NONE)
             | _ => NONE)
      | infer _ TT = SOME Unit
      | infer ctx (Pair (a, b)) =
          (case (infer ctx a, infer ctx b) of
               (SOME ta, SOME tb) => SOME (Prod (ta, tb))
             | _ => NONE)
      | infer ctx (Fst e) =
          (case infer ctx e of SOME (Prod (t1, _)) => SOME t1 | _ => NONE)
      | infer ctx (Snd e) =
          (case infer ctx e of SOME (Prod (_, t2)) => SOME t2 | _ => NONE)
      | infer ctx (Inl (e, tyR)) =
          (case infer ctx e of SOME te => SOME (Sum (te, tyR)) | NONE => NONE)
      | infer ctx (Inr (tyL, e)) =
          (case infer ctx e of SOME te => SOME (Sum (tyL, te)) | NONE => NONE)
      | infer ctx (Case (e, x, l, y, r)) =
          (case infer ctx e of
               SOME (Sum (tL, tR)) =>
                 (case (infer ((x, tL) :: ctx) l, infer ((y, tR) :: ctx) r) of
                      (SOME t1, SOME t2) => if tyEq t1 t2 then SOME t1 else NONE
                    | _ => NONE)
             | _ => NONE)
  end

  fun check ctx e t =
    case infer ctx e of SOME t' => tyEq t' t | NONE => false

  (* ------------------------------------------------------------------ Engine B: Algorithm-W *)
  (* Encode STLC types as Rewrite terms; fresh type vars from a counter; solve
     unification constraints incrementally by composing substitutions. *)
  local
    structure R = Rewrite

    (* [tvar] encodes a type variable of an annotation or the context: as a
       hole to solve, or as a name that is as rigid as it is to [infer] *)
    fun encode tvar =
      let
        fun enc (TVar a)      = tvar a
          | enc (Base b)      = R.App ("base_" ^ b, [])
          | enc Unit          = R.App ("unit", [])
          | enc (Arr (a, b))  = R.App ("arr",  [enc a, enc b])
          | enc (Prod (a, b)) = R.App ("prod", [enc a, enc b])
          | enc (Sum (a, b))  = R.App ("sum",  [enc a, enc b])
      in enc end

    (* compose: result s such that apply s = apply s2 o apply s1 *)
    fun compose (s2, s1) =
      (List.map (fn (x, t) => (x, R.apply s2 t)) s1)
      @ (List.filter (fn (x, _) => not (List.exists (fn (y, _) => y = x) s1)) s2)

    fun unifyAcc s (a, b) =
      case R.unify (R.apply s a) (R.apply s b) of
          SOME s' => SOME (compose (s', s))
        | NONE => NONE

    fun solve tvar ctx term =
      let
        val enc = encode tvar
        val counter = ref 0
        fun fresh () =
          let val n = !counter in counter := n + 1; R.Var ("?t" ^ Int.toString n) end

        (* gather: ctx maps term-var -> Rewrite term; returns (subst, type) option.
           subst accumulates constraints; type is the encoded result type. *)
        fun gather s env (V x) =
              (case List.find (fn (k, _) => k = x) env of
                   SOME (_, t) => SOME (s, t)
                 | NONE => NONE)
          | gather s env (Lam (x, t, b)) =
              let val dom = enc t
              in case gather s ((x, dom) :: env) b of
                     SOME (s1, tb) => SOME (s1, R.App ("arr", [dom, tb]))
                   | NONE => NONE
              end
          | gather s env (App (f, a)) =
              (case gather s env f of
                   NONE => NONE
                 | SOME (s1, tf) =>
                     (case gather s1 env a of
                          NONE => NONE
                        | SOME (s2, ta) =>
                            let val res = fresh ()
                            in case unifyAcc s2 (tf, R.App ("arr", [ta, res])) of
                                   SOME s3 => SOME (s3, res)
                                 | NONE => NONE
                            end))
          | gather s _ TT = SOME (s, R.App ("unit", []))
          | gather s env (Pair (a, b)) =
              (case gather s env a of
                   NONE => NONE
                 | SOME (s1, ta) =>
                     (case gather s1 env b of
                          NONE => NONE
                        | SOME (s2, tb) => SOME (s2, R.App ("prod", [ta, tb]))))
          | gather s env (Fst e) =
              (case gather s env e of
                   NONE => NONE
                 | SOME (s1, te) =>
                     let val a = fresh () and b = fresh ()
                     in case unifyAcc s1 (te, R.App ("prod", [a, b])) of
                            SOME s2 => SOME (s2, a)
                          | NONE => NONE
                     end)
          | gather s env (Snd e) =
              (case gather s env e of
                   NONE => NONE
                 | SOME (s1, te) =>
                     let val a = fresh () and b = fresh ()
                     in case unifyAcc s1 (te, R.App ("prod", [a, b])) of
                            SOME s2 => SOME (s2, b)
                          | NONE => NONE
                     end)
          | gather s env (Inl (e, tyR)) =
              (case gather s env e of
                   NONE => NONE
                 | SOME (s1, te) => SOME (s1, R.App ("sum", [te, enc tyR])))
          | gather s env (Inr (tyL, e)) =
              (case gather s env e of
                   NONE => NONE
                 | SOME (s1, te) => SOME (s1, R.App ("sum", [enc tyL, te])))
          | gather s env (Case (e, x, l, y, r)) =
              (case gather s env e of
                   NONE => NONE
                 | SOME (s1, te) =>
                     let val tL = fresh () and tR = fresh ()
                     in case unifyAcc s1 (te, R.App ("sum", [tL, tR])) of
                            NONE => NONE
                          | SOME s2 =>
                              (case gather s2 ((x, tL) :: env) l of
                                   NONE => NONE
                                 | SOME (s3, tl) =>
                                     (case gather s3 ((y, tR) :: env) r of
                                          NONE => NONE
                                        | SOME (s4, tr) =>
                                            (case unifyAcc s4 (tl, tr) of
                                                 SOME s5 => SOME (s5, tl)
                                               | NONE => NONE)))
                     end)

        val env0 = List.map (fn (x, t) => (x, enc t)) ctx
      in
        case gather [] env0 term of
            NONE => NONE
          | SOME (s, t) =>
              let
                val solved = R.apply s t
                (* canonicalize the variables left unsolved to a0, a1, ... in
                   order of first appearance, and decode back to ty. *)
                val names = ref ([] : (string * string) list)
                val n = ref 0
                fun canon v =
                  case List.find (fn (k, _) => k = v) (!names) of
                      SOME (_, nm) => nm
                    | NONE =>
                        let val nm = "a" ^ Int.toString (!n)
                        in n := !n + 1; names := !names @ [(v, nm)]; nm end
                fun dec (R.Var v) = TVar (canon v)
                  | dec (R.App ("unit", [])) = Unit
                  | dec (R.App ("arr", [a, b])) = Arr (dec a, dec b)
                  | dec (R.App ("prod", [a, b])) = Prod (dec a, dec b)
                  | dec (R.App ("sum", [a, b])) = Sum (dec a, dec b)
                  | dec (R.App (sym, [])) =
                      if String.isPrefix "base_" sym
                      then Base (String.extract (sym, 5, NONE))
                      else if String.isPrefix "tv_" sym
                      then TVar (String.extract (sym, 3, NONE))
                      else raise Type ("decode: " ^ sym)
                  | dec _ = raise Type "decode: malformed"
              in
                SOME (dec solved)
              end
      end
  in
    val inferW      = solve (fn a => R.Var ("u_" ^ a))
    val inferWRigid = solve (fn a => R.App ("tv_" ^ a, []))
  end

  (* ------------------------------------------------------------------ principalType *)
  (* Canonicalize type variables to a0, a1, ... in order of first appearance,
     so two types that differ only by tvar names compare structurally equal. *)
  local
    fun canonTy t =
      let
        val names = ref ([] : (string * string) list)
        val n = ref 0
        fun nm v =
          case List.find (fn (k, _) => k = v) (!names) of
              SOME (_, r) => r
            | NONE =>
                let val r = "a" ^ Int.toString (!n)
                in n := !n + 1; names := !names @ [(v, r)]; r end
        fun go (TVar v)      = TVar (nm v)
          | go (Base b)      = Base b
          | go Unit          = Unit
          | go (Arr (a, b))  = Arr (go a, go b)
          | go (Prod (a, b)) = Prod (go a, go b)
          | go (Sum (a, b))  = Sum (go a, go b)
      in go t end
  in
    fun principalType term =
      case (infer [] term, inferWRigid [] term) of
          (NONE, NONE) => NONE
        | (SOME ta, SOME tb) =>
            if tyEq (canonTy ta) (canonTy tb) then SOME ta
            else raise Disagree
              (tyToString ta ^ " (infer) vs " ^ tyToString tb ^ " (inferW)")
        | (SOME ta, NONE) =>
            raise Disagree ("infer says " ^ tyToString ta ^ ", inferW says ill-typed")
        | (NONE, SOME tb) =>
            raise Disagree ("inferW says " ^ tyToString tb ^ ", infer says ill-typed")
  end

  (* ------------------------------------------------------------------ small-step *)
  (* Capture-avoiding substitution of `s` for free `x` in `t`. *)
  local
    fun mem x xs = List.exists (fn y => y = x) xs
    fun freshFor (base, avoid) =
      let
        fun try k =
          let val cand = base ^ "$" ^ Int.toString k
          in if mem cand avoid then try (k + 1) else cand end
      in try 0 end
  in
    fun subst x s t =
      let
        val sfv = freeVars s
        fun go (V y) = if y = x then s else V y
          | go (Lam (y, ty, b)) =
              if y = x then Lam (y, ty, b)        (* shadowed *)
              else if mem y sfv then
                let val y' = freshFor (y, x :: sfv @ freeVars b)
                in Lam (y', ty, go (subst y (V y') b)) end
              else Lam (y, ty, go b)
          | go (App (f, a)) = App (go f, go a)
          | go TT = TT
          | go (Pair (a, b)) = Pair (go a, go b)
          | go (Fst e) = Fst (go e)
          | go (Snd e) = Snd (go e)
          | go (Inl (e, ty)) = Inl (go e, ty)
          | go (Inr (ty, e)) = Inr (ty, go e)
          | go (Case (e, u, l, v, r)) =
              let
                fun branch (w, body) =
                  if w = x then (w, body)
                  else if mem w sfv then
                    let val w' = freshFor (w, x :: sfv @ freeVars body)
                    in (w', go (subst w (V w') body)) end
                  else (w, go body)
                val (u', l') = branch (u, l)
                val (v', r') = branch (v, r)
              in Case (go e, u', l', v', r') end
      in go t end
  end

  (* one leftmost-outermost reduction; NONE if normal. *)
  fun step (App (Lam (x, _, b), a)) = SOME (subst x a b)
    | step (Fst (Pair (a, _))) = SOME a
    | step (Snd (Pair (_, b))) = SOME b
    | step (Case (Inl (e, _), x, l, _, _)) = SOME (subst x e l)
    | step (Case (Inr (_, e), _, _, y, r)) = SOME (subst y e r)
    | step (App (f, a)) =
        (case step f of SOME f' => SOME (App (f', a))
                      | NONE => (case step a of SOME a' => SOME (App (f, a')) | NONE => NONE))
    | step (Lam (x, ty, b)) =
        (case step b of SOME b' => SOME (Lam (x, ty, b')) | NONE => NONE)
    | step (Pair (a, b)) =
        (case step a of SOME a' => SOME (Pair (a', b))
                      | NONE => (case step b of SOME b' => SOME (Pair (a, b')) | NONE => NONE))
    | step (Fst e) = (case step e of SOME e' => SOME (Fst e') | NONE => NONE)
    | step (Snd e) = (case step e of SOME e' => SOME (Snd e') | NONE => NONE)
    | step (Inl (e, ty)) = (case step e of SOME e' => SOME (Inl (e', ty)) | NONE => NONE)
    | step (Inr (ty, e)) = (case step e of SOME e' => SOME (Inr (ty, e')) | NONE => NONE)
    | step (Case (e, x, l, y, r)) =
        (case step e of
             SOME e' => SOME (Case (e', x, l, y, r))
           | NONE =>
               (case step l of
                    SOME l' => SOME (Case (e, x, l', y, r))
                  | NONE => (case step r of
                                 SOME r' => SOME (Case (e, x, l, y, r'))
                               | NONE => NONE)))
    | step (V _) = NONE
    | step TT = NONE

  fun normSmallBounded limit t =
    let
      fun loop (k, cur) =
        case step cur of
            NONE => SOME cur
          | SOME nxt => if k <= 0 then NONE else loop (k - 1, nxt)
    in loop (limit, t) end

  fun normSmall t =
    case normSmallBounded 100000 t of SOME nf => nf | NONE => raise Diverge

  (* ------------------------------------------------------------------ NbE *)
  (* Semantic values: functions are SML closures (HOAS); neutrals are stuck
     terms whose head is a variable.  Reification reads values back to
     beta-normal terms, generating fresh binder names from a counter. *)
  local
    datatype value =
        VNeu of neutral
      | VLam of string * ty * (value -> value)
      | VTT
      | VPair of value * value
      | VInl of value * ty
      | VInr of ty * value
    and neutral =
        NVar of string
      | NApp of neutral * value
      | NFst of neutral
      | NSnd of neutral
      | NCase of neutral * (string * ty * (value -> value))
                         * (string * ty * (value -> value))

    (* beta steps left before giving up; NONE for no limit. Every infinite
       evaluation passes through [vApp] infinitely often. *)
    val fuel = ref (NONE : int option)
    fun burn () =
      case !fuel of
          NONE => ()
        | SOME n => if n <= 0 then raise Diverge else fuel := SOME (n - 1)

    fun vApp (VLam (_, _, f)) a = (burn (); f a)
      | vApp (VNeu n) a = VNeu (NApp (n, a))
      | vApp _ _ = raise Type "NbE: applied non-function"

    fun vFst (VPair (a, _)) = a
      | vFst (VNeu n) = VNeu (NFst n)
      | vFst _ = raise Type "NbE: fst of non-pair"

    fun vSnd (VPair (_, b)) = b
      | vSnd (VNeu n) = VNeu (NSnd n)
      | vSnd _ = raise Type "NbE: snd of non-pair"

    fun lookupEnv [] x = raise Type ("NbE: unbound " ^ x)
      | lookupEnv ((k, v) :: r) x = if k = x then v else lookupEnv r x

    fun eval env (V x) = lookupEnv env x
      | eval env (Lam (x, ty, b)) =
          VLam (x, ty, fn a => eval ((x, a) :: env) b)
      | eval env (App (f, a)) = vApp (eval env f) (eval env a)
      | eval _ TT = VTT
      | eval env (Pair (a, b)) = VPair (eval env a, eval env b)
      | eval env (Fst e) = vFst (eval env e)
      | eval env (Snd e) = vSnd (eval env e)
      | eval env (Inl (e, ty)) = VInl (eval env e, ty)
      | eval env (Inr (ty, e)) = VInr (ty, eval env e)
      | eval env (Case (e, x, l, y, r)) =
          (case eval env e of
               VInl (v, _) => eval ((x, v) :: env) l
             | VInr (_, v) => eval ((y, v) :: env) r
             | VNeu n =>
                 VNeu (NCase (n,
                   (x, Unit, fn a => eval ((x, a) :: env) l),
                   (y, Unit, fn a => eval ((y, a) :: env) r)))
             | _ => raise Type "NbE: case on non-sum")

    val counter = ref 0
    (* the free variables of the term, which binder names must not capture *)
    val avoid = ref ([] : string list)
    fun fresh base =
      let
        val n = !counter
        val name = base ^ "#" ^ Int.toString n
      in
        counter := n + 1;
        if List.exists (fn x => x = name) (!avoid) then fresh base else name
      end

    fun reify (VLam (x, ty, f)) =
          let val z = fresh x
          in Lam (z, ty, reify (f (VNeu (NVar z)))) end
      | reify VTT = TT
      | reify (VPair (a, b)) = Pair (reify a, reify b)
      | reify (VInl (v, ty)) = Inl (reify v, ty)
      | reify (VInr (ty, v)) = Inr (ty, reify v)
      | reify (VNeu n) = reifyNeu n
    and reifyNeu (NVar x) = V x
      | reifyNeu (NApp (n, v)) = App (reifyNeu n, reify v)
      | reifyNeu (NFst n) = Fst (reifyNeu n)
      | reifyNeu (NSnd n) = Snd (reifyNeu n)
      | reifyNeu (NCase (n, (x, tx, l), (y, ty, r))) =
          let
            val zx = fresh x and zy = fresh y
          in
            Case (reifyNeu n,
                  zx, reify (l (VNeu (NVar zx))),
                  zy, reify (r (VNeu (NVar zy))))
          end
  in
    fun nbe limit t =
      let val free = freeVars t
      in
        counter := 0; avoid := free; fuel := limit;
        reify (eval (List.map (fn x => (x, VNeu (NVar x))) free) t)
      end

    fun normNbE t = nbe NONE t
    (* evaluation is eager, so on an untypable term it can loop on an argument
       that small-step reduction discards; a closed typable term always has a
       normal form, however many steps it takes *)
    fun normNbEBounded t =
      nbe (case infer [] t of SOME _ => NONE | NONE => SOME 1000000) t
  end

  (* the cross-check: both normalizers must agree on well-typed terms. *)
  fun normalize t =
    let
      val a = normSmall t
      val b = normNbEBounded t
    in
      if termEq a b then a
      else raise Disagree
        ("normSmall: " ^ termToString a ^ " vs normNbE: " ^ termToString b)
    end

  (* ------------------------------------------------------------------ Curry-Howard *)
  fun typeToProp Unit          = Logic.TrueP
    | typeToProp (Base b)      = Logic.Var b
    | typeToProp (TVar a)      = Logic.Var a
    | typeToProp (Arr (a, b))  = Logic.Imp (typeToProp a, typeToProp b)
    | typeToProp (Prod (a, b)) = Logic.And (typeToProp a, typeToProp b)
    | typeToProp (Sum _)       = raise BridgeScope "Sum is out of bridge scope"

  (* Elaborate a closed, well-typed {Arr,Prod,Unit} term to a Proof.proof.
     `env` maps term variables to their propositions. *)
  local
    fun elab env (V x) =
          (case List.find (fn (k, _) => k = x) env of
               SOME (_, p) => Proof.Assume p
             | NONE => raise Type ("free variable " ^ x))
      | elab env (Lam (x, ty, b)) =
          let val p = typeToProp ty
          in Proof.ImpI (p, elab ((x, p) :: env) b) end
      | elab env (App (f, a)) = Proof.ImpE (elab env f, elab env a)
      | elab _ TT = Proof.TrueI
      | elab env (Pair (a, b)) = Proof.AndI (elab env a, elab env b)
      | elab env (Fst e) = Proof.AndE1 (elab env e)
      | elab env (Snd e) = Proof.AndE2 (elab env e)
      | elab _ (Inl _) = raise BridgeScope "Inl out of bridge scope"
      | elab _ (Inr _) = raise BridgeScope "Inr out of bridge scope"
      | elab _ (Case _) = raise BridgeScope "Case out of bridge scope"
  in
    fun termToProof term =
      case infer [] term of
          NONE => raise Type "termToProof: ill-typed term"
        | SOME _ => elab [] term
  end

  fun proves term ty =
    (Proof.isTheorem (termToProof term) (typeToProp ty))
    handle _ => false
end
