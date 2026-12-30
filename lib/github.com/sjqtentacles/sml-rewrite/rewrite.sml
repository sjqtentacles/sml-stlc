(* rewrite.sml - implementation of the REWRITE signature. *)

structure Rewrite :> REWRITE =
struct
  datatype term = Var of string | App of string * term list

  type subst = (string * term) list
  type rule  = term * term
  type rules = rule list

  exception Loop

  (* ---- basic term operations ---- *)

  fun termEq (Var a) (Var b) = a = b
    | termEq (App (f, fs)) (App (g, gs)) =
        f = g andalso eqList fs gs
    | termEq _ _ = false
  and eqList [] [] = true
    | eqList (x :: xs) (y :: ys) = termEq x y andalso eqList xs ys
    | eqList _ _ = false

  fun isVar (Var _) = true
    | isVar _ = false

  fun size (Var _) = 1
    | size (App (_, args)) = List.foldl (fn (a, n) => n + size a) 1 args

  (* sorted, unique variable list *)
  fun insSorted (x, []) = [x]
    | insSorted (x, y :: ys) =
        (case String.compare (x, y) of
           LESS => x :: y :: ys
         | EQUAL => y :: ys
         | GREATER => y :: insSorted (x, ys))
  fun vars t =
    let
      fun go (Var x) acc = insSorted (x, acc)
        | go (App (_, args)) acc = List.foldl (fn (a, ac) => go a ac) acc args
    in
      go t []
    end

  fun toString (Var x) = x
    | toString (App (f, [])) = f
    | toString (App (f, args)) =
        f ^ "(" ^ String.concatWith "," (List.map toString args) ^ ")"

  (* ---- substitution ---- *)

  fun lookup x [] = NONE
    | lookup x ((y, t) :: rest) = if x = y then SOME t else lookup x rest

  fun apply s (Var x) = (case lookup x s of SOME t => t | NONE => Var x)
    | apply s (App (f, args)) = App (f, List.map (apply s) args)

  (* compose: (apply (compose s2 s1) t) = (apply s2 (apply s1 t)) *)
  fun compose s2 s1 =
    let
      val s1' = List.map (fn (x, t) => (x, apply s2 t)) s1
      val s2' = List.filter (fn (x, _) => not (isSome (lookup x s1'))) s2
    in
      s1' @ s2'
    end

  (* ---- matching (one-way) ---- *)

  fun match pat t =
    let
      fun go (Var x) t s =
            (case lookup x s of
               NONE => SOME ((x, t) :: s)
             | SOME u => if termEq u t then SOME s else NONE)
        | go (App (f, fs)) (App (g, gs)) s =
            if f = g andalso length fs = length gs
            then goList fs gs s
            else NONE
        | go (App _) (Var _) _ = NONE
      and goList [] [] s = SOME s
        | goList (p :: ps) (a :: as_) s =
            (case go p a s of NONE => NONE | SOME s' => goList ps as_ s')
        | goList _ _ _ = NONE
    in
      go pat t []
    end

  (* ---- unification ---- *)

  fun occurs x (Var y) = x = y
    | occurs x (App (_, args)) = List.exists (occurs x) args

  fun unify a b =
    let
      fun uni (Var x) (Var y) s =
            if x = y then SOME s else SOME (bind x (Var y) s)
        | uni (Var x) t s =
            if occurs x t then NONE else SOME (bind x t s)
        | uni t (Var x) s =
            if occurs x t then NONE else SOME (bind x t s)
        | uni (App (f, fs)) (App (g, gs)) s =
            if f = g andalso length fs = length gs
            then uniList fs gs s
            else NONE
      and uniList [] [] s = SOME s
        | uniList (x :: xs) (y :: ys) s =
            (case uni (apply s x) (apply s y) s of
               NONE => NONE
             | SOME s' => uniList xs ys s')
        | uniList _ _ _ = NONE
      (* extend s with x := t and re-apply across the whole substitution *)
      and bind x t s =
            let val s' = List.map (fn (y, u) => (y, apply [(x, t)] u)) s
            in (x, t) :: s' end
    in
      case uni a b [] of
        NONE => NONE
      | SOME s =>
          (* resolve so the result is idempotent *)
          SOME (List.map (fn (x, t) => (x, apply s t)) s)
    end

  (* ---- rewriting ---- *)

  fun ruleStep ((l, r) :: rest) t =
        (case match l t of
           SOME s => SOME (apply s r)
         | NONE => ruleStep rest t)
    | ruleStep [] _ = NONE

  fun rewrite1 rules t =
    case ruleStep rules t of
      SOME t' => SOME t'
    | NONE =>
        (case t of
           Var _ => NONE
         | App (f, args) =>
             (case rewriteArgs rules [] args of
                NONE => NONE
              | SOME args' => SOME (App (f, args'))))
  and rewriteArgs _ _ [] = NONE
    | rewriteArgs rules pre (a :: post) =
        (case rewrite1 rules a of
           SOME a' => SOME (List.rev pre @ (a' :: post))
         | NONE => rewriteArgs rules (a :: pre) post)

  fun normalizeBounded cap rules t =
    let
      (* look for a redex before checking the budget: a term that reaches its
         normal form in exactly `cap` steps is within the cap. *)
      fun loop n u =
        case rewrite1 rules u of
          NONE => SOME u
        | SOME u' => if n <= 0 then NONE else loop (n - 1) u'
    in
      loop cap t
    end

  val normalizeCap = 100000
  fun normalize rules t =
    case normalizeBounded normalizeCap rules t of
      SOME u => u
    | NONE => raise Loop

  fun joinable rules a b = termEq (normalize rules a) (normalize rules b)

  (* ---- precedence + LPO ---- *)

  (* symbols listed highest-first: precedenceOf [a,b,c] makes a>b>c *)
  fun precedenceOf order (f, g) =
    let
      fun idx _ [] = ~1
        | idx i (x :: xs) = if x = f then i else idx (i + 1) xs
      fun jdx _ [] = ~1
        | jdx j (y :: ys) = if y = g then j else jdx (j + 1) ys
      val i = idx 0 order
      val j = jdx 0 order
    in
      i >= 0 andalso j >= 0 andalso i < j
    end

  fun lpoGt prec s t =
    if termEq s t then false
    else
      case s of
        Var _ => false
      | App (f, ss) =>
          let
            val case1 = List.exists (fn si => termEq si t orelse lpoGt prec si t) ss
          in
            if case1 then true
            else
              case t of
                Var _ => false  (* case1 already covered "var occurs in s" *)
              | App (g, ts) =>
                  List.all (fn tj => lpoGt prec s tj) ts
                  andalso (prec (f, g) orelse (f = g andalso lexGt prec ss ts))
          end
  and lexGt _ [] [] = false
    | lexGt prec (x :: xs) (y :: ys) =
        if termEq x y then lexGt prec xs ys else lpoGt prec x y
    | lexGt _ _ _ = false

  (* ---- critical pairs ---- *)

  (* rename every variable in a term with a fixed prefix *)
  fun renameTerm pfx (Var x) = Var (pfx ^ x)
    | renameTerm pfx (App (f, args)) = App (f, List.map (renameTerm pfx) args)
  fun renameRule pfx (l, r) = (renameTerm pfx l, renameTerm pfx r)

  (* all non-variable subterms of t with a rebuild context replacing that
     subterm. *)
  fun subtermCtx t =
    let
      fun go u mk =
        case u of
          Var _ => []
        | App (f, args) =>
            (u, mk) :: argsCtx f [] args mk
      and argsCtx _ _ [] _ = []
        | argsCtx f pre (a :: post) mk =
            let
              val mk' = fn na => mk (App (f, List.rev pre @ (na :: post)))
            in
              go a mk' @ argsCtx f (a :: pre) post mk
            end
    in
      go t (fn x => x)
    end

  fun criticalPairs r1 r2 =
    let
      val (l1, rr1) = renameRule "@1_" r1
      val (l2, rr2) = renameRule "@2_" r2
      val subs = subtermCtx l1
      fun cpOf (sub, ctx) =
        case unify sub l2 of
          NONE => NONE
        | SOME s =>
            let
              val left  = apply s rr1
              val right = apply s (ctx rr2)
            in
              if termEq left right then NONE else SOME (left, right)
            end
    in
      List.mapPartial cpOf subs
    end

  (* ---- Knuth-Bendix completion ---- *)

  fun reducible rules t = isSome (rewrite1 rules t)

  (* an unordered equation, normalised to a canonical orientation for dedup *)
  fun eqSize (a, b) = size a + size b
  fun samePair (a1, b1) (a2, b2) =
    (termEq a1 a2 andalso termEq b1 b2) orelse (termEq a1 b2 andalso termEq b1 a2)
  fun addEq eqs p =
    if termEq (#1 p) (#2 p) then eqs
    else if List.exists (samePair p) eqs then eqs
    else p :: eqs

  (* pick the smallest equation (fair, best-first selection) *)
  fun pickSmallest [] = NONE
    | pickSmallest (e :: es) =
        let
          fun go best bsz seen [] = (best, seen)
            | go best bsz seen (x :: xs) =
                if eqSize x < bsz then go x (eqSize x) (best :: seen) xs
                else go best bsz (x :: seen) xs
          val (best, rest) = go e (eqSize e) [] es
        in
          SOME (best, rest)
        end

  (* rename a rule's variables to a canonical x,y,z,u,v,w,x6,... sequence in
     order of first appearance (lhs then rhs), so completed rules read cleanly
     and are reproducible. *)
  fun canonRule (l, r) =
    let
      fun appVars t acc =
        case t of
          Var x => if List.exists (fn y => y = x) acc then acc else acc @ [x]
        | App (_, args) => List.foldl (fn (a, ac) => appVars a ac) acc args
      val vs = appVars r (appVars l [])
      val names = ["x", "y", "z", "u", "v", "w"]
      fun nameAt i = if i < length names then List.nth (names, i) else "x" ^ Int.toString i
      val sub = List.tabulate (length vs, fn i => (List.nth (vs, i), Var (nameAt i)))
    in
      (apply sub l, apply sub r)
    end

  fun complete prec maxSteps equations =
    let
      fun orient (s, t) =
        if lpoGt prec s t then SOME (s, t)
        else if lpoGt prec t s then SOME (t, s)
        else NONE

      fun allCps newRule rs =
        List.concat
          (List.map (fn ru => criticalPairs newRule ru @ criticalPairs ru newRule) rs)
        @ criticalPairs newRule newRule

      fun loop steps eqs rs =
          case pickSmallest eqs of
            NONE => SOME (List.map canonRule (List.rev rs))
          | SOME ((s, t), rest) =>
              if steps >= maxSteps then NONE
              else
              let
                val s' = normalize rs s
                val t' = normalize rs t
              in
                if termEq s' t' then loop (steps + 1) rest rs
                else
                  case orient (s', t') of
                    NONE => NONE
                  | SOME (l, r) =>
                      let
                        val newRule = (l, r)
                        (* interreduce: collapse rules whose lhs the new rule
                           reduces (back to equations), simplify rhs of the rest. *)
                        fun classify ((l2, r2), (keep, toE)) =
                          if reducible [newRule] l2
                          then (keep, (l2, r2) :: toE)
                          else ((l2, normalize (newRule :: rs) r2) :: keep, toE)
                        val (keep, toE) = List.foldr classify ([], []) rs
                        val rs' = newRule :: keep
                        (* normalise new equations against rs' and drop trivials *)
                        val raw = toE @ allCps newRule rs'
                        fun normEq (a, b) =
                          let val a' = normalize rs' a and b' = normalize rs' b
                          in if termEq a' b' then NONE else SOME (a', b') end
                        val fresh = List.mapPartial normEq raw
                        val eqs' = List.foldl (fn (p, acc) => addEq acc p) rest fresh
                      in
                        loop (steps + 1) eqs' rs'
                      end
              end
    in
      (* a normalisation that hits its own step cap also ends completion *)
      loop 0 equations [] handle Loop => NONE
    end
end
