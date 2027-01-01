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

  (* ================================================================
     Additions.  Nothing above this line is changed, and nothing above
     calls anything below.
     ================================================================ *)

  (* ---- internal: red-black map (Okasaki, "Red-black trees in a functional
     setting", JFP 1999), with the comparison passed in ---- *)

  datatype rbColor = RbRed | RbBlack
  datatype ('k, 'v) rb = RbE | RbT of rbColor * ('k, 'v) rb * 'k * 'v * ('k, 'v) rb

  fun rbFind cmp k t =
    let
      fun go RbE = NONE
        | go (RbT (_, l, k', v, r)) =
            (case cmp (k, k') of
               LESS => go l
             | GREATER => go r
             | EQUAL => SOME v)
    in
      go t
    end

  fun rbBalance (RbBlack, RbT (RbRed, RbT (RbRed, a, xk, xv, b), yk, yv, c), zk, zv, d) =
        RbT (RbRed, RbT (RbBlack, a, xk, xv, b), yk, yv, RbT (RbBlack, c, zk, zv, d))
    | rbBalance (RbBlack, RbT (RbRed, a, xk, xv, RbT (RbRed, b, yk, yv, c)), zk, zv, d) =
        RbT (RbRed, RbT (RbBlack, a, xk, xv, b), yk, yv, RbT (RbBlack, c, zk, zv, d))
    | rbBalance (RbBlack, a, xk, xv, RbT (RbRed, RbT (RbRed, b, yk, yv, c), zk, zv, d)) =
        RbT (RbRed, RbT (RbBlack, a, xk, xv, b), yk, yv, RbT (RbBlack, c, zk, zv, d))
    | rbBalance (RbBlack, a, xk, xv, RbT (RbRed, b, yk, yv, RbT (RbRed, c, zk, zv, d))) =
        RbT (RbRed, RbT (RbBlack, a, xk, xv, b), yk, yv, RbT (RbBlack, c, zk, zv, d))
    | rbBalance (c, l, k, v, r) = RbT (c, l, k, v, r)

  fun rbInsert cmp (k, v) t =
    let
      fun ins RbE = RbT (RbRed, RbE, k, v, RbE)
        | ins (RbT (c, l, k', v', r)) =
            (case cmp (k, k') of
               LESS => rbBalance (c, ins l, k', v', r)
             | GREATER => rbBalance (c, l, k', v', ins r)
             | EQUAL => RbT (c, l, k, v, r))
    in
      case ins t of
        RbT (_, l, k', v', r) => RbT (RbBlack, l, k', v', r)
      | RbE => RbE
    end

  (* bindings in increasing key order; the tree is only logarithmically deep *)
  fun rbToList t =
    let
      fun go RbE acc = acc
        | go (RbT (_, l, k, v, r)) acc = go l ((k, v) :: go r acc)
    in
      go t []
    end
  fun rbKeys t = List.map (fn (k, _) => k) (rbToList t)
  fun rbMapValues f t =
    case t of
      RbE => RbE
    | RbT (c, l, k, v, r) => RbT (c, rbMapValues f l, k, f v, rbMapValues f r)

  fun strFind x m = rbFind String.compare x m
  fun strAdd (x, v) m = rbInsert String.compare (x, v) m
  fun strSetOf xs = List.foldl (fn (x, s) => strAdd (x, ()) s) RbE xs
  fun strMem s x = isSome (strFind x s)

  (* ---- terms ---- *)

  (* pre-order fold over every node, without recursion on the depth *)
  fun foldNodes f acc t =
    let
      fun go [] acc = acc
        | go ([] :: rest) acc = go rest acc
        | go ((u :: us) :: rest) acc =
            (case u of
               Var _ => go (us :: rest) (f (u, acc))
             | App (_, args) => go (args :: us :: rest) (f (u, acc)))
    in
      go [[t]] acc
    end

  fun compare (a, b) =
    let
      fun go [] = EQUAL
        | go (([], []) :: rest) = go rest
        | go (([], _ :: _) :: _) = LESS
        | go ((_ :: _, []) :: _) = GREATER
        | go ((x :: xs, y :: ys) :: rest) =
            (case (x, y) of
               (Var p, Var q) =>
                 (case String.compare (p, q) of
                    EQUAL => go ((xs, ys) :: rest)
                  | ord => ord)
             | (Var _, App _) => LESS
             | (App _, Var _) => GREATER
             | (App (f, fs), App (g, gs)) =>
                 (case String.compare (f, g) of
                    EQUAL => go ((fs, gs) :: (xs, ys) :: rest)
                  | ord => ord))
    in
      go [([a], [b])]
    end

  fun pairCmp ((a1, b1), (a2, b2)) =
    case compare (a1, a2) of
      EQUAL => compare (b1, b2)
    | ord => ord

  fun subterms t = List.rev (foldNodes (op ::) [] t)

  fun symbols t =
    rbKeys (foldNodes (fn (App (f, _), s) => strAdd (f, ()) s | (_, s) => s) RbE t)

  fun keyCompare ((f, m), (g, n)) =
    case String.compare (f, g) of
      EQUAL => Int.compare (m, n)
    | ord => ord

  fun arities ts =
    let
      fun one (t, s) =
        foldNodes (fn (App (f, args), s) => rbInsert keyCompare ((f, length args), ()) s
                    | (_, s) => s) s t
    in
      rbKeys (List.foldl one RbE ts)
    end

  fun wellFormed sg =
    let
      val set = List.foldl (fn (k, s) => rbInsert keyCompare (k, ()) s) RbE sg
    in
      fn t =>
        foldNodes (fn (App (f, args), ok) =>
                        ok andalso isSome (rbFind keyCompare (f, length args) set)
                    | (_, ok) => ok) true t
    end

  (* variable -> number of occurrences *)
  fun varCounts t =
    foldNodes (fn (Var x, m) => strAdd (x, 1 + getOpt (strFind x m, 0)) m
                | (_, m) => m) RbE t

  fun isRule (l, r) =
    not (isVar l) andalso
    let val lv = varCounts l
    in foldNodes (fn (Var x, ok) => ok andalso isSome (strFind x lv) | (_, ok) => ok) true r
    end

  fun isLeftLinear rules =
    List.all (fn (l, _) => List.all (fn (_, n) => n = 1) (rbToList (varCounts l))) rules

  fun isCollapsing (_, r) = isVar r

  fun isDuplicating (l, r) =
    let val lv = varCounts l
    in List.exists (fn (x, n) => n > getOpt (strFind x lv, 0)) (rbToList (varCounts r))
    end

  fun isErasing (l, r) =
    let val rv = varCounts r
    in List.exists (fn (x, _) => not (isSome (strFind x rv))) (rbToList (varCounts l))
    end

  fun isGroundRule (l, r) =
    let fun ground t = foldNodes (fn (u, ok) => ok andalso not (isVar u)) true t
    in ground l andalso ground r
    end

  (* ---- printing in one pass ---- *)

  datatype assoc = LEFT | RIGHT
  type infixOp = {sym : string, prec : int, assoc : assoc}
  type syntax  = {vars : string list, infixes : infixOp list}

  datatype piece = PT of term | PS of string

  (* prints what `toString` prints when `infixOf` knows no operator, but
     collects the pieces and concatenates once *)
  fun showWith infixOf t =
    let
      fun opOf (App (f, [_, _])) = infixOf f
        | opOf _ = NONE
      fun wrap left (p, a) child tail =
        let
          val bare =
            case opOf child of
              NONE => true
            | SOME (q, ca) =>
                (* at equal strength the parser closes a left operand only
                   after a LEFT operator, and lets any operator into the
                   right operand of a RIGHT one *)
                q > p orelse (q = p andalso (if left then ca = LEFT else a = RIGHT))
        in
          if bare then PT child :: tail
          else PS "(" :: PT child :: PS ")" :: tail
        end
      fun go [] acc = String.concat (List.rev acc)
        | go (PS s :: rest) acc = go rest (s :: acc)
        | go (PT (Var x) :: rest) acc = go rest (x :: acc)
        | go (PT (App (f, [])) :: rest) acc = go rest (f :: acc)
        | go (PT (u as App (f, a :: more)) :: rest) acc =
            (case (opOf u, more) of
               (SOME pa, [b]) =>
                 go (wrap true pa a (PS " " :: PS f :: PS " " :: wrap false pa b rest)) acc
             | _ =>
                 go (PT a :: List.foldl (fn (x, tl) => PS "," :: PT x :: tl)
                                        (PS ")" :: rest) (List.rev more))
                    ("(" :: f :: acc))
    in
      go [PT t] []
    end

  fun show t = showWith (fn _ => NONE) t

  fun ruleToString (l, r) = show l ^ " -> " ^ show r

  fun infixTable (ops : infixOp list) =
    List.foldl (fn ({sym, prec, assoc}, m) =>
                   if isSome (strFind sym m) then m else strAdd (sym, (prec, assoc)) m)
               RbE ops

  fun toStringInfix ops =
    let val table = infixTable ops
    in fn t => showWith (fn f => strFind f table) t
    end

  (* ---- substitutions ---- *)

  fun domain (s : subst) = rbKeys (List.foldl (fn ((x, _), m) => strAdd (x, ()) m) RbE s)

  fun restrict vs (s : subst) =
    let val keep = strSetOf vs
    in List.filter (fn (x, _) => strMem keep x) s
    end

  (* is `t` an instance of `pat`?  A matcher over a map, with a work list *)
  fun instOf pat t =
    let
      fun zipOnto ([], [], acc) = SOME acc
        | zipOnto (x :: xs, y :: ys, acc) = zipOnto (xs, ys, (x, y) :: acc)
        | zipOnto _ = NONE
      fun go [] _ = true
        | go ((Var x, u) :: rest) m =
            (case strFind x m of
               NONE => go rest (strAdd (x, u) m)
             | SOME u' => termEq u' u andalso go rest m)
        | go ((App _, Var _) :: _) _ = false
        | go ((App (f, fs), App (g, gs)) :: rest) m =
            f = g andalso
            (case zipOnto (fs, gs, rest) of
               NONE => false
             | SOME work => go work m)
    in
      go [(pat, t)] RbE
    end

  fun isInstance s t = instOf t s
  fun isVariant a b = instOf a b andalso instOf b a
  fun pairTerm (l, r) = App ("", [l, r])
  fun ruleSubsumes r1 r2 = instOf (pairTerm r1) (pairTerm r2)
  fun ruleVariant r1 r2 = isVariant (pairTerm r1) (pairTerm r2)

  fun renameApart avoid t =
    let
      val av = strSetOf avoid
      val tv = rbKeys (varCounts t)
      val used0 = List.foldl (fn (x, s) => strAdd (x, ()) s) av tv
      fun fresh x used i =
        let val c = x ^ "_" ^ Int.toString i
        in if strMem used c then fresh x used (i + 1) else c
        end
      fun pick (x, (m, used)) =
        if strMem av x then
          let val c = fresh x used 1
          in (strAdd (x, c) m, strAdd (c, ()) used)
          end
        else (m, used)
      val (m, _) = List.foldl pick (RbE, used0) tv
      fun ren (Var x) = (case strFind x m of SOME y => Var y | NONE => Var x)
        | ren (App (f, args)) = App (f, List.map ren args)
    in
      ren t
    end

  fun lgg a b =
    let
      fun names (Var x, s) = strAdd (x, ()) s
        | names (_, s) = s
      val used = foldNodes names (foldNodes names RbE a) b
      val table = ref RbE
      val next = ref 1
      fun fresh () =
        let val c = "g" ^ Int.toString (!next)
        in next := !next + 1; if strMem used c then fresh () else c
        end
      fun gen p =
        case rbFind pairCmp p (!table) of
          SOME v => Var v
        | NONE =>
            let val v = fresh ()
            in table := rbInsert pairCmp (p, v) (!table); Var v
            end
      fun go (s, t) =
        case (s, t) of
          (App (f, fs), App (g, gs)) =>
            if f = g andalso length fs = length gs
            then App (f, ListPair.map go (fs, gs))
            else gen (s, t)
        | (Var x, Var y) => if x = y then s else gen (s, t)
        | _ => gen (s, t)
    in
      go (a, b)
    end

  fun unifyAll ps =
    unify (App ("", List.map (fn (a, _) => a) ps)) (App ("", List.map (fn (_, b) => b) ps))

  (* ---- positions ---- *)

  type pos = int list

  (* one level of context, innermost first in a list: the symbol, the index
     of the hole, the arguments before it (reversed) and after it *)
  type frame = string * int * term list * term list

  fun plug (frames : frame list) u =
    List.foldl (fn ((f, _, pre, post), acc) => App (f, List.revAppend (pre, acc :: post)))
               u frames
  fun posOf (frames : frame list) : pos =
    List.foldl (fn ((_, i, _, _), acc) => i :: acc) [] frames

  (* pre-order fold over (context, subterm), without recursion on the depth *)
  fun foldCtx g acc t =
    let
      fun go [] acc = acc
        | go ((_, _, _, _, []) :: rest) acc = go rest acc
        | go ((fr, f, i, pre, u :: us) :: rest) acc =
            let
              val here : frame list = (f, i, pre, us) :: fr
              val acc' = g (here, u, acc)
              val next = (fr, f, i + 1, u :: pre, us)
            in
              case u of
                Var _ => go (next :: rest) acc'
              | App (h, args) => go ((here, h, 0, [], args) :: next :: rest) acc'
            end
      val acc0 = g ([], t, acc)
    in
      case t of
        Var _ => acc0
      | App (h, args) => go [([], h, 0, [], args)] acc0
    end

  (* the first (context, subterm) in pre-order that `g` accepts *)
  fun findCtx g t =
    let
      fun go [] = NONE
        | go ((_, _, _, _, []) :: rest) = go rest
        | go ((fr, f, i, pre, u :: us) :: rest) =
            let
              val here : frame list = (f, i, pre, us) :: fr
            in
              case g (here, u) of
                SOME x => SOME x
              | NONE =>
                  let val next = (fr, f, i + 1, u :: pre, us)
                  in
                    case u of
                      Var _ => go (next :: rest)
                    | App (h, args) => go ((here, h, 0, [], args) :: next :: rest)
                  end
            end
    in
      case g ([], t) of
        SOME x => SOME x
      | NONE =>
          (case t of
             Var _ => NONE
           | App (h, args) => go [([], h, 0, [], args)])
    end

  fun positions t = List.rev (foldCtx (fn (fr, _, acc) => posOf fr :: acc) [] t)

  fun splitAt (xs, i) =
    let
      fun go (_, [], _) = NONE
        | go (pre, x :: post, 0) = SOME (pre, x, post)
        | go (pre, x :: post, k) = go (x :: pre, post, k - 1)
    in
      if i < 0 then NONE else go ([], xs, i)
    end

  fun descend t (p : pos) =
    let
      fun go (t, [], fr : frame list) = SOME (fr, t)
        | go (Var _, _ :: _, _) = NONE
        | go (App (f, args), i :: p, fr) =
            (case splitAt (args, i) of
               NONE => NONE
             | SOME (pre, a, post) => go (a, p, (f, i, pre, post) :: fr))
    in
      go (t, p, [])
    end

  fun subtermAt t p =
    case descend t p of
      NONE => NONE
    | SOME (_, u) => SOME u

  fun replaceAt t p u =
    case descend t p of
      NONE => NONE
    | SOME (fr, _) => SOME (plug fr u)

  fun rewriteAt (l, r) p t =
    case descend t p of
      NONE => NONE
    | SOME (fr, u) =>
        (case match l u of
           NONE => NONE
         | SOME s => SOME (plug fr (apply s r)))

  (* every rule that matches `u`: (index, matcher, right side), by index *)
  fun hits rules u =
    let
      fun go (_, [], acc) = List.rev acc
        | go (i, (l, r) :: rest, acc) =
            (case match l u of
               SOME s => go (i + 1, rest, (i, s, r) :: acc)
             | NONE => go (i + 1, rest, acc))
    in
      go (0, rules, [])
    end

  fun firstHit rules u =
    let
      fun go (_, []) = NONE
        | go (i, (l, r) :: rest) =
            (case match l u of
               SOME s => SOME (i, s, r)
             | NONE => go (i + 1, rest))
    in
      go (0, rules)
    end

  fun redexes rules t =
    List.rev
      (foldCtx (fn (fr, u, acc) =>
                   case hits rules u of
                     [] => acc
                   | hs =>
                       let val p = posOf fr
                       in List.foldl (fn ((i, _, _), a) => (p, i) :: a) acc hs
                       end) [] t)

  fun reducts rules t =
    List.rev
      (foldCtx (fn (fr, u, acc) =>
                   List.foldl (fn ((_, s, r), a) => plug fr (apply s r) :: a) acc
                              (hits rules u)) [] t)

  fun normalizeTrace cap rules t =
    let
      fun redex (fr, u) =
        case firstHit rules u of
          NONE => NONE
        | SOME (i, s, r) => SOME (fr, i, apply s r)
      fun loop n u acc =
        case findCtx redex u of
          NONE => SOME (List.rev acc)
        | SOME (fr, i, v) =>
            if n <= 0 then NONE
            else
              let val u' = plug fr v
              in loop (n - 1) u' ((posOf fr, i, u') :: acc)
              end
    in
      loop cap t []
    end

  fun joinableWithin n rules a b =
    let
      fun add (t, (set, fresh)) =
        if isSome (rbFind compare t set) then (set, fresh)
        else (rbInsert compare (t, ()) set, t :: fresh)
      fun expand set frontier =
        List.foldl (fn (t, acc) => List.foldl add acc (reducts rules t)) (set, []) frontier
      fun meets frontier other =
        List.exists (fn t => isSome (rbFind compare t other)) frontier
      (* before round k: `sa` is what `a` reaches in fewer than k steps *)
      fun loop k (sa, fa) (sb, fb) =
        if k <= 0 orelse (List.null fa andalso List.null fb) then false
        else
          let val (sa', fa') = expand sa fa
          in
            meets fa' sb orelse
            let val (sb', fb') = expand sb fb
            in meets fb' sa' orelse loop (k - 1) (sa', fa') (sb', fb')
            end
          end
    in
      termEq a b orelse
      loop n (rbInsert compare (a, ()) RbE, [a]) (rbInsert compare (b, ()) RbE, [b])
    end

  (* ---- strategies ---- *)

  datatype strategy =
      LeftmostOutermost
    | LeftmostInnermost
    | ParallelOutermost
    | ParallelInnermost

  fun innerStep rules t =
    case t of
      Var _ => ruleStep rules t
    | App (f, args) =>
        (case innerArgs rules [] args of
           SOME args' => SOME (App (f, args'))
         | NONE => ruleStep rules t)
  and innerArgs _ _ [] = NONE
    | innerArgs rules pre (a :: post) =
        (case innerStep rules a of
           SOME a' => SOME (List.revAppend (pre, a' :: post))
         | NONE => innerArgs rules (a :: pre) post)

  (* the flag says whether a redex was found, not whether the term changed *)
  fun parOuter rules t =
    case ruleStep rules t of
      SOME t' => (t', true)
    | NONE =>
        (case t of
           Var _ => (t, false)
         | App (f, args) =>
             let val rs = List.map (parOuter rules) args
             in
               if List.exists (fn (_, hit) => hit) rs
               then (App (f, List.map (fn (u, _) => u) rs), true)
               else (t, false)
             end)

  fun parInner rules t =
    let
      fun atRoot () =
        case ruleStep rules t of
          SOME t' => (t', true)
        | NONE => (t, false)
    in
      case t of
        Var _ => atRoot ()
      | App (f, args) =>
          let val rs = List.map (parInner rules) args
          in
            if List.exists (fn (_, hit) => hit) rs
            then (App (f, List.map (fn (u, _) => u) rs), true)
            else atRoot ()
          end
    end

  fun rewrite1With strat rules t =
    case strat of
      LeftmostOutermost => rewrite1 rules t
    | LeftmostInnermost => innerStep rules t
    | ParallelOutermost =>
        (case parOuter rules t of (t', true) => SOME t' | _ => NONE)
    | ParallelInnermost =>
        (case parInner rules t of (t', true) => SOME t' | _ => NONE)

  (* the loop of `normalizeBounded` over any step function *)
  fun iterate step cap t =
    let
      fun loop n u =
        case step u of
          NONE => SOME u
        | SOME u' => if n <= 0 then NONE else loop (n - 1) u'
    in
      loop cap t
    end

  (* ---- compiled rule sets ---- *)

  (* `table` maps (root symbol, arity) to the rules whose left side has
     that root, in list order.  A rule whose left side is a variable matches
     every term, so with one in the system nothing is ever in normal form;
     `anyVar` records that and the normalisers answer NONE at once. *)
  type index = {rules : rules,
                table : (string * int, rule list) rb,
                anyVar : bool}

  fun compile (rules : rules) : index =
    let
      fun add (rule as (l, _), m) =
        case l of
          Var _ => m
        | App (f, args) =>
            let val k = (f, length args)
            in rbInsert keyCompare (k, rule :: getOpt (rbFind keyCompare k m, [])) m
            end
    in
      {rules = rules,
       table = rbMapValues List.rev (List.foldl add RbE rules),
       anyVar = List.exists (fn (l, _) => isVar l) rules}
    end

  fun indexRules (ix : index) = #rules ix

  (* only asked when no left side is a variable *)
  fun candidates (ix : index) t =
    case t of
      Var _ => []
    | App (f, args) => getOpt (rbFind keyCompare (f, length args) (#table ix), [])

  fun stepIx ix t =
    case ruleStep (candidates ix t) t of
      SOME t' => SOME t'
    | NONE =>
        (case t of
           Var _ => NONE
         | App (f, args) =>
             (case stepArgsIx ix [] args of
                NONE => NONE
              | SOME args' => SOME (App (f, args'))))
  and stepArgsIx _ _ [] = NONE
    | stepArgsIx ix pre (a :: post) =
        (case stepIx ix a of
           SOME a' => SOME (List.revAppend (pre, a' :: post))
         | NONE => stepArgsIx ix (a :: pre) post)

  fun normalizeIndexed cap (ix : index) t =
    if #anyVar ix then NONE else iterate (stepIx ix) cap t

  exception Budget

  (* Leftmost-innermost normalisation by evaluation.  Arguments are
     normalised first, left to right; after a step at the root the matcher
     binds variables to normal forms, so only the non-variable part of the
     right side is looked at again.  This takes the same steps, in the same
     order, as repeating the leftmost-innermost step from the root.  With a
     rule whose left side is a variable every term is a redex, so there is
     no normal form to return. *)
  fun normalizeInnermost cap (ix : index) t =
    if #anyVar ix then NONE
    else
      let
        val budget = ref (if cap > 0 then cap else 0)
        fun find [] _ = NONE
          | find ((l, r) :: rest) u =
              (case match l u of
                 SOME s => SOME (s, r)
               | NONE => find rest u)
        fun norm (Var x) = Var x
          | norm (App (f, args)) = root f (List.map norm args)
        and root f args =
          let val u = App (f, args)
          in
            case find (candidates ix u) u of
              NONE => u
            | SOME (s, r) =>
                if !budget <= 0 then raise Budget
                else (budget := !budget - 1; inst s r)
          end
        and inst s (Var x) = (case lookup x s of SOME u => u | NONE => Var x)
          | inst s (App (f, args)) = root f (List.map (inst s) args)
      in
        SOME (norm t) handle Budget => NONE
      end

  fun normalizeWith strat cap rules t =
    case strat of
      LeftmostOutermost => normalizeBounded cap rules t
    | LeftmostInnermost => normalizeInnermost cap (compile rules) t
    | _ => iterate (rewrite1With strat rules) cap t

  (* ---- critical pairs with positions ---- *)

  (* every overlap of r2 into r1, in the order `criticalPairs` visits them *)
  fun overlaps r1 r2 =
    let
      val (l1, rr1) = renameRule "@1_" r1
      val (l2, rr2) = renameRule "@2_" r2
      fun at (_, Var _, acc) = acc
        | at (fr, u, acc) =
            (case unify u l2 of
               NONE => acc
             | SOME s =>
                 {pos = posOf fr, peak = apply s l1, left = apply s rr1,
                  right = apply s (plug fr rr2)} :: acc)
    in
      List.rev (foldCtx at [] l1)
    end

  fun criticalPairsAt r1 r2 =
    let
      val same = ruleVariant r1 r2
    in
      List.filter (fn {pos, left, right, ...} =>
                      not (same andalso List.null pos andalso termEq left right))
                  (overlaps r1 r2)
    end

  (* the non-trivial pairs, optionally without the root overlap *)
  fun overlapPairs skipRoot r1 r2 =
    List.mapPartial
      (fn {pos, left, right, ...} =>
          if (skipRoot andalso List.null pos) orelse termEq left right then NONE
          else SOME (left, right))
      (overlaps r1 r2)

  (* rename variables to x, y, z, u, v, w, x6, x7, ... in order of first
     appearance across the list of terms *)
  val canonNames = Vector.fromList ["x", "y", "z", "u", "v", "w"]
  fun canonTerms ts =
    let
      val seen = ref RbE
      val count = ref 0
      fun name i = if i < 6 then Vector.sub (canonNames, i) else "x" ^ Int.toString i
      fun ren (Var x) =
            (case strFind x (!seen) of
               SOME y => Var y
             | NONE =>
                 let val y = name (!count)
                 in seen := strAdd (x, y) (!seen); count := !count + 1; Var y
                 end)
        | ren (App (f, args)) = App (f, List.map ren args)
    in
      List.map ren ts
    end
  fun canonPair (a, b) =
    case canonTerms [a, b] of
      [a', b'] => (a', b')
    | _ => (a, b)
  (* the same for an equation, whichever way round it was given *)
  fun canonEq (a, b) =
    let
      val p = canonPair (a, b)
      val q = canonPair (b, a)
    in
      if pairCmp (q, p) = LESS then q else p
    end

  (* each rule into each rule, every overlap once.  The root overlap of two
     different rules is the same pair from either side, so it is left out
     from the second, unless the first has a variable as its left side: that
     has no non-variable position to overlap at.  The root overlap of a rule
     with itself is trivial, and left out, when the right side has no
     variable of its own; otherwise it is a pair like any other, since the
     two copies can put different terms there. *)
  fun systemPairs (rules : rules) =
    let
      fun withLater (_, []) acc = acc
        | withLater (r as (l, _), k :: ks) acc =
            withLater (r, ks)
              (List.revAppend (overlapPairs (not (isVar l)) k r,
                 List.revAppend (overlapPairs false r k, acc)))
      fun go [] acc = List.rev acc
        | go (r :: rest) acc =
            go rest (withLater (r, rest)
                       (List.revAppend (overlapPairs (isRule r) r r, acc)))
    in
      go rules []
    end

  fun allCriticalPairs rules =
    let
      fun add (p, (seen, acc)) =
        let val c = canonEq p
        in
          if isSome (rbFind pairCmp c seen) then (seen, acc)
          else (rbInsert pairCmp (c, ()) seen, c :: acc)
        end
      val (_, acc) = List.foldl add (RbE, []) (systemPairs rules)
    in
      List.rev acc
    end

  fun unjoinableCriticalPairs cap rules =
    let
      val ix = compile rules
      fun go [] acc = SOME (List.rev acc)
        | go ((p as (a, b)) :: rest) acc =
            (case (normalizeInnermost cap ix a, normalizeInnermost cap ix b) of
               (SOME a', SOME b') => go rest (if termEq a' b' then acc else p :: acc)
             | _ => NONE)
    in
      go (allCriticalPairs rules) []
    end

  fun isLocallyConfluent cap rules =
    case unjoinableCriticalPairs cap rules of
      NONE => NONE
    | SOME ps => SOME (List.null ps)

  fun allOverlaps p (rules : rules) =
    List.all (fn r1 => List.all (fn r2 => List.all p (criticalPairsAt r1 r2)) rules) rules

  fun isOrthogonal rules = isLeftLinear rules andalso allOverlaps (fn _ => false) rules
  fun isOverlay rules = allOverlaps (fn {pos, ...} => List.null pos) rules
  fun terminatesByLpo prec (rules : rules) = List.all (fn (l, r) => lpoGt prec l r) rules

  (* ---- Knuth-Bendix order ---- *)

  (* a term with the weight of every subterm *)
  datatype weighed = W of LargeInt.int * term * weighed list

  (* two terms side by side: are they equal, and the pairs of their
     arguments where the roots agree in symbol and arity *)
  datatype paired = P of weighed * weighed * bool * paired list

  fun kboGt {weight, varWeight, prec} s t =
    let
      val w0 = Int.toLarge varWeight
      fun weigh u =
        case u of
          Var _ => W (w0, u, [])
        | App (f, args) =>
            let val ks = List.map weigh args
            in W (List.foldl (fn (W (w, _, _), acc) => acc + w) (Int.toLarge (weight f)) ks,
                  u, ks)
            end
      fun pair (a as W (_, u, ks), b as W (_, v, kv)) =
        case (u, v) of
          (Var x, Var y) => P (a, b, x = y, [])
        | (App (f, _), App (g, _)) =>
            if f = g andalso length ks = length kv then
              let val kids = ListPair.map pair (ks, kv)
              in P (a, b, List.all (fn P (_, _, e, _) => e) kids, kids)
              end
            else P (a, b, false, [])
        | _ => P (a, b, false, [])
      (* per variable: occurrences on the left minus on the right, with the
         number of variables where that is negative *)
      fun bump d (x, (m, neg)) =
        let
          val old = getOpt (strFind x m, 0)
          val new = old + d
          val neg' =
            if old < 0 andalso new >= 0 then neg - 1
            else if old >= 0 andalso new < 0 then neg + 1
            else neg
        in
          (strAdd (x, new) m, neg')
        end
      fun count d u bal = foldNodes (fn (Var x, b) => bump d (x, b) | (_, b) => b) bal u
      (* u = f(f(...f(x))) for one unary f, at least once *)
      fun isChain x (App (f, [u])) =
            let
              fun go (Var y) = y = x
                | go (App (g, [v])) = g = f andalso go v
                | go _ = false
            in
              go u
            end
        | isChain _ _ = false
      fun gt (P (W (wu, u, _), W (wv, v, _), eq, kids)) (bal as (_, neg)) =
        not eq andalso neg = 0 andalso
        (wu > wv orelse
         (wu = wv andalso
          (case (u, v) of
             (_, Var x) => isChain x u
           | (Var _, _) => false
           | (App (f, _), App (g, _)) => prec (f, g) orelse lex kids bal)))
      (* the first pair of arguments that differ decides.  Its balance is the
         parent's less that of the later arguments; the earlier ones are
         equal and add nothing.  So every node is counted once. *)
      and lex [] _ = false
        | lex ((k as P (_, _, eq, _)) :: rest) bal =
            if eq then lex rest bal
            else
              gt k (List.foldl (fn (P (W (_, a, _), W (_, b, _), _, _), bl) =>
                                   count 1 b (count ~1 a bl)) bal rest)
    in
      gt (pair (weigh s, weigh t)) (count ~1 t (count 1 s (RbE, 0)))
    end

  fun kboAdmissible {weight, varWeight, prec} (sg : (string * int) list) =
    let
      val special = List.filter (fn (f, n) => n = 1 andalso weight f = 0) sg
      (* the same name at another arity is another symbol, and `prec`, which
         sees names only, cannot put f above it *)
      fun above (f, _) = List.all (fn (g, n) => if g = f then n = 1 else prec (f, g)) sg
      (* two different special symbols must each be above the other; look at
         that first so that a strict `prec` fails at once *)
      fun twoSpecial ((f, _) :: rest) =
            (case List.find (fn (g, _) => g <> f) rest of
               NONE => true
             | SOME (g, _) => prec (f, g) andalso prec (g, f))
        | twoSpecial [] = true
    in
      varWeight > 0
      andalso List.all (fn (f, n) => weight f >= 0 andalso (n > 0 orelse weight f >= varWeight)) sg
      andalso twoSpecial special
      andalso List.all above special
    end

  (* ---- completion that reports ---- *)

  datatype outcome =
      Completed    of rules
    | Unorientable of rules * (term * term) list
    | StepLimit    of rules * (term * term) list
    | SizeLimit    of rules * (term * term) list

  datatype inference =
      Delete   of term * term
    | Orient   of (term * term) * rule
    | Postpone of term * term
    | Collapse of rule * rule
    | Simplify of rule * rule
    | Deduce   of term * term

  (* leftist heap (Crane 1972; Okasaki, "Purely Functional Data Structures",
     section 3.1) *)
  datatype 'a heap = HpE | HpT of int * 'a * 'a heap * 'a heap
  fun hpRank HpE = 0
    | hpRank (HpT (r, _, _, _)) = r
  fun hpMake (x, a, b) =
    if hpRank a >= hpRank b then HpT (hpRank b + 1, x, a, b)
    else HpT (hpRank a + 1, x, b, a)
  fun hpMerge le (h, HpE) = h
    | hpMerge le (HpE, h) = h
    | hpMerge le (h1 as HpT (_, x, a1, b1), h2 as HpT (_, y, a2, b2)) =
        if le (x, y) then hpMake (x, a1, hpMerge le (b1, h2))
        else hpMake (y, a2, hpMerge le (h1, b2))

  exception Limit
  exception TooBig

  (* a term with the size of every subterm, none above the cap in force *)
  datatype sized = Z of int * term * sized list

  (* the node f(args), or TooBig; the sum never passes `cap`, so it cannot
     overflow *)
  fun sizedApp cap f (args : sized list) =
    let
      fun add (Z (n, _, _), acc) = if n > cap - acc then raise TooBig else acc + n
      val n = if cap < 1 then raise TooBig else List.foldl add 1 args
    in
      Z (n, App (f, List.map (fn Z (_, t, _) => t) args), args)
    end
  fun sizedVar cap x = if cap < 1 then raise TooBig else Z (1, Var x, [])
  fun toSized cap (Var x) = sizedVar cap x
    | toSized cap (App (f, args)) = sizedApp cap f (List.map (toSized cap) args)

  (* `match` against a sized term *)
  fun matchSized pat t =
    let
      fun go (Var x) (t as Z (_, u, _)) s =
            (case lookup x s of
               NONE => SOME ((x, t) :: s)
             | SOME (Z (_, u', _)) => if termEq u' u then SOME s else NONE)
        | go (App (f, fs)) (Z (_, App (g, _), ks)) s =
            if f = g then goList fs ks s else NONE
        | go (App _) (Z (_, Var _, _)) _ = NONE
      and goList [] [] s = SOME s
        | goList (p :: ps) (k :: ks) s =
            (case go p k s of NONE => NONE | SOME s' => goList ps ks s')
        | goList _ _ _ = NONE
    in
      go pat t []
    end

  (* `normalizeInnermost maxRewrite` that makes no term of more than `cap`
     nodes.  Raises Limit or TooBig, whichever it meets first. *)
  fun normalizeSized {maxRewrite, cap} (ix : index) t =
    let
      val budget = ref (if maxRewrite > 0 then maxRewrite else 0)
      fun find [] _ = NONE
        | find ((l, r) :: rest) u =
            (case matchSized l u of
               SOME s => SOME (s, r)
             | NONE => find rest u)
      fun root f args =
        let val u as Z (_, t, _) = sizedApp cap f args
        in
          case find (candidates ix t) u of
            NONE => u
          | SOME (s, r) =>
              if !budget <= 0 then raise Limit
              else (budget := !budget - 1; inst s r)
        end
      and inst s (Var x) = (case lookup x s of SOME u => u | NONE => sizedVar cap x)
        | inst s (App (f, args)) = root f (List.map (inst s) args)
      fun norm (Var x) = sizedVar cap x
        | norm (App (f, args)) = root f (List.map norm args)
    in
      if #anyVar ix then raise Limit
      else let val Z (_, u, _) = norm t in u end
    end

  (* Unification on a graph: one node per subterm, one per variable, merged
     by union-find (Baader and Nipkow, section 4.8).  A most general unifier
     can be exponentially larger than the two terms; here it is never
     written out, only its size is, so an overlap above the cap is noticed
     before it is built. *)
  datatype ucell = UVar of string | UApp of string * unode list
  and unode = U of {cell : ucell ref, up : unode option ref, rank : int ref,
                    info : uinfo ref}
  (* `Done NONE` is a term above the cap *)
  and uinfo = Fresh | Busy | Done of sized option

  exception NoUnifier

  (* unify u and v; the result applies the unifier to a term, and raises
     TooBig if that gives more than `cap` nodes *)
  fun unifySized cap u v =
    let
      val table = ref RbE
      fun node c = U {cell = ref c, up = ref NONE, rank = ref 0, info = ref Fresh}
      fun conv (Var x) =
            (case strFind x (!table) of
               SOME nd => nd
             | NONE =>
                 let val nd = node (UVar x)
                 in table := strAdd (x, nd) (!table); nd
                 end)
        | conv (App (f, args)) = node (UApp (f, List.map conv args))
      (* union by rank keeps these chains logarithmic *)
      fun find (nd as U {up, ...}) = case !up of NONE => nd | SOME nd' => find nd'
      fun union (a as U ra, b as U rb) cell =
        if !(#rank ra) < !(#rank rb) then (#up ra := SOME b; #cell rb := cell)
        else
          (if !(#rank ra) = !(#rank rb) then #rank ra := !(#rank ra) + 1 else ();
           #up rb := SOME a; #cell ra := cell)
      fun zipOnto ([], [], acc) = acc
        | zipOnto (x :: xs, y :: ys, acc) = zipOnto (xs, ys, (x, y) :: acc)
        | zipOnto _ = raise NoUnifier
      fun merge [] = ()
        | merge ((x, y) :: rest) =
            let
              val a as U ra = find x
              val b as U rb = find y
            in
              if #up ra = #up rb then merge rest
              else
                case (!(#cell ra), !(#cell rb)) of
                  (UVar _, c) => (union (a, b) c; merge rest)
                | (c, UVar _) => (union (a, b) c; merge rest)
                | (c as UApp (f, fs), UApp (g, gs)) =>
                    if f <> g then raise NoUnifier
                    else
                      let val work = zipOnto (fs, gs, rest)
                      in union (a, b) c; merge work
                      end
            end
      fun capped make = SOME (make ()) handle TooBig => NONE
      (* visits every node once, and goes on after one that is too big:
         a cycle further on still means that there is no unifier *)
      fun resolve nd =
        let val U {cell, info, ...} = find nd
        in
          case !info of
            Done r => r
          | Busy => raise NoUnifier
          | Fresh =>
              let
                val () = info := Busy
                val r =
                  case !cell of
                    UVar x => capped (fn () => sizedVar cap x)
                  | UApp (f, args) =>
                      let val rs = List.map resolve args
                      in
                        if List.all isSome rs
                        then capped (fn () => sizedApp cap f (List.map valOf rs))
                        else NONE
                      end
              in
                info := Done r; r
              end
        end
      fun inst (Var x) =
            (case strFind x (!table) of
               NONE => sizedVar cap x
             | SOME nd => (case resolve nd of SOME t => t | NONE => raise TooBig))
        | inst (App (f, args)) = sizedApp cap f (List.map inst args)
      val a = conv u
      val b = conv v
    in
      (merge [(a, b)]; ignore (resolve a); SOME (fn t => let val Z (_, t', _) = inst t in t' end))
      handle NoUnifier => NONE
    end

  (* `overlapPairs` that raises TooBig rather than make a pair with a side
     of more than `cap` nodes *)
  fun overlapPairsSized cap skipRoot r1 r2 =
    let
      val (l1, rr1) = renameRule "@1_" r1
      val (l2, rr2) = renameRule "@2_" r2
      fun sameRoot (App (f, _)) = (case l2 of App (g, _) => f = g | Var _ => true)
        | sameRoot (Var _) = false
      fun at (fr, u, acc) =
        if not (sameRoot u) orelse (skipRoot andalso List.null fr) then acc
        else
          case unifySized cap u l2 of
            NONE => acc
          | SOME inst =>
              let
                val left = inst rr1
                val right = inst (plug fr rr2)
              in
                if termEq left right then acc else (left, right) :: acc
              end
    in
      List.rev (foldCtx at [] l1)
    end

  fun completeTrace {order, maxSteps, maxRewrite, maxSize} equations =
    let
      val nf = normalizeSized {maxRewrite = maxRewrite, cap = maxSize}
      val overlapPairs = overlapPairsSized maxSize
      fun orient (s, t) =
        if order s t then SOME (s, t)
        else if order t s then SOME (t, s)
        else NONE

      (* the queue: smallest equation first, equal sizes in `compare` order,
         so copies of one equation leave it one after the other *)
      fun le ((n1 : int, p1), (n2, p2)) =
        n1 < n2 orelse (n1 = n2 andalso pairCmp (p1, p2) <> GREATER)
      fun push ((a, b), h) =
        if termEq a b then h
        else
          let val (p as (a', b')) = canonEq (a, b)
          in hpMerge le (HpT (1, (size a' + size b', p), HpE, HpE), h)
          end
      fun dropSame p h =
        case h of
          HpT (_, (_, q), l, r) =>
            if pairCmp (p, q) = EQUAL then dropSame p (hpMerge le (l, r)) else h
        | HpE => h
      fun pop h =
        case h of
          HpE => NONE
        | HpT (_, (_, p), l, r) => SOME (p, dropSame p (hpMerge le (l, r)))
      (* what is left: the queue in its order, then the equations set aside *)
      fun remaining h postponed =
        let
          fun drain h acc =
            case pop h of
              NONE => List.revAppend (acc, List.rev postponed)
            | SOME (p, h') => drain h' (p :: acc)
        in
          drain h []
        end

      (* process one equation; `rs` is newest first *)
      fun step ((s, t), heap, postponed, rs, ix, trace) =
        let
          val s' = nf ix s
          val t' = nf ix t
        in
          if termEq s' t' then (heap, postponed, rs, ix, Delete (s, t) :: trace)
          else
            case orient (s', t') of
              NONE =>
                let val p = canonEq (s', t')
                in (heap, p :: postponed, rs, ix, Postpone p :: trace)
                end
            | SOME lr =>
                let
                  val newRule = canonPair lr
                  val withNew = compile (List.rev (newRule :: rs))
                  (* a rule whose left side the new rule rewrites goes back
                     to the equations; the others get their right sides
                     normalised *)
                  fun classify (old as (l2, r2), (keep, heap, trace)) =
                    if reducible [newRule] l2
                    then (keep, push (old, heap), Collapse (old, newRule) :: trace)
                    else
                      let val r2' = nf withNew r2
                      in
                        if termEq r2 r2' then (old :: keep, heap, trace)
                        else ((l2, r2') :: keep, heap,
                              Simplify (old, (l2, r2')) :: trace)
                      end
                  val (keep, heap1, trace1) =
                    List.foldl classify ([], heap, Orient ((s', t'), newRule) :: trace)
                               (List.rev rs)
                  val rs' = newRule :: keep
                  val ix' = compile (List.rev rs')
                  val cps =
                    List.foldl (fn (k, acc) =>
                                   List.revAppend (overlapPairs true k newRule,
                                     List.revAppend (overlapPairs false newRule k, acc)))
                               (List.rev (overlapPairs true newRule newRule))
                               (List.rev keep)
                  fun deduce ((a, b), (heap, trace)) =
                    let
                      val a' = nf ix' a
                      val b' = nf ix' b
                    in
                      if termEq a' b' then (heap, trace)
                      else
                        let val p = canonEq (a', b')
                        in (push (p, heap), Deduce p :: trace)
                        end
                    end
                  val (heap2, trace2) = List.foldl deduce (heap1, trace1) (List.rev cps)
                in
                  (* the equations set aside get another try *)
                  (List.foldl push heap2 postponed, [], rs', ix', trace2)
                end
        end

      fun loop (steps, heap, postponed, rs, ix, trace) =
        case pop heap of
          NONE =>
            (if List.null postponed then Completed (List.rev rs)
             else Unorientable (List.rev rs, List.rev postponed),
             List.rev trace)
        | SOME (eq, heap') =>
            let
              (* a step that runs into a limit is dropped as a whole *)
              fun stop result =
                (result (List.rev rs, remaining heap postponed), List.rev trace)
              val (next, why) =
                if steps >= maxSteps then (NONE, StepLimit)
                else
                  (SOME (step (eq, heap', postponed, rs, ix, trace)), StepLimit)
                  handle Limit => (NONE, StepLimit)
                       | TooBig => (NONE, SizeLimit)
            in
              case next of
                NONE => stop why
              | SOME (heap2, post2, rs2, ix2, trace2) =>
                  loop (steps + 1, heap2, post2, rs2, ix2, trace2)
            end
    in
      loop (0, List.foldl push HpE equations, [], [], compile [], [])
    end

  fun completeWith cfg equations =
    let val (result, _) = completeTrace cfg equations
    in result
    end

  (* ---- reading terms ---- *)

  datatype 'a parsed =
      Parsed of 'a
    | ParseError of {offset : int, message : string}

  datatype tok = TName of string | TLParen | TRParen | TComma
               | TArrow | TEq | TSep | TBad | TEnd

  exception ParseFail of int * string

  (* tokens with their offsets, ending in TEnd.  In rules mode a line end
     outside parentheses is a separator.  A character that starts no token
     becomes TBad and ends the list: whether it is the first error is for the
     parser to find out, which accepts TBad nowhere. *)
  fun lexTokens rulesMode s =
    let
      val n = String.size s
      fun isId c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'" orelse c = #"@"
      fun isSym c = Char.contains "!#$%&*+-/:<=>?\\^|~." c
      fun run p i = if i < n andalso p (String.sub (s, i)) then run p (i + 1) else i
      fun go i depth acc =
        if i >= n then List.rev ((TEnd, n) :: acc)
        else
          let val c = String.sub (s, i)
          in
            if c = #"\n" then
              go (i + 1) depth
                 (if rulesMode andalso depth = 0 then (TSep, i) :: acc else acc)
            else if c = #" " orelse c = #"\t" orelse c = #"\r" then go (i + 1) depth acc
            else if c = #"(" then go (i + 1) (depth + 1) ((TLParen, i) :: acc)
            else if c = #")" then
              go (i + 1) (if depth > 0 then depth - 1 else 0) ((TRParen, i) :: acc)
            else if c = #"," then go (i + 1) depth ((TComma, i) :: acc)
            else if c = #";" then go (i + 1) depth ((TSep, i) :: acc)
            else if isId c then
              let val j = run isId i
              in go j depth ((TName (String.substring (s, i, j - i)), i) :: acc)
              end
            else if isSym c then
              let
                val j = run isSym i
                val w = String.substring (s, i, j - i)
                val tk = if w = "->" then TArrow else if w = "=" then TEq else TName w
              in
                go j depth ((tk, i) :: acc)
              end
            else List.rev ((TEnd, n) :: (TBad, i) :: acc)
          end
    in
      Vector.fromList (go 0 0 [])
    end

  (* recursive descent with precedence climbing.  `tok (i + 1)` is only
     asked for when token i is not the final TEnd, so every index is valid. *)
  fun parseUsing ({vars, infixes} : syntax) rulesMode s =
    let
      val toks = lexTokens rulesMode s
      fun tok i = let val (t, _) = Vector.sub (toks, i) in t end
      fun fail i msg =
        let val (t, off) = Vector.sub (toks, i)
        in raise ParseFail (off, if t = TBad then "unexpected character" else msg)
        end
      val varSet = strSetOf vars
      val ops = infixTable infixes
      fun operand i =
        case tok i of
          TName f =>
            (case tok (i + 1) of
               TLParen =>
                 if tok (i + 2) = TRParen then (App (f, []), i + 3)
                 else arguments f (i + 2) []
             | _ => (if strMem varSet f then Var f else App (f, []), i + 1))
        | TLParen =>
            let val (t, j) = expr NONE (i + 1)
            in if tok j = TRParen then (t, j + 1) else fail j "expected )"
            end
        | _ => fail i "expected a term"
      and arguments f i acc =
        let val (t, j) = expr NONE i
        in
          case tok j of
            TComma => arguments f (j + 1) (t :: acc)
          | TRParen => (App (f, List.rev (t :: acc)), j + 1)
          | _ => fail j "expected , or )"
        end
      (* `min` is the least binding strength allowed: (p, true) admits only
         operators above p, (p, false) also those at p *)
      and expr min i =
        let val (l, j) = operand i
        in climb min l j
        end
      and climb min l j =
        case tok j of
          TName f =>
            (case strFind f ops of
               NONE => (l, j)
             | SOME (p, a) =>
                 let
                   val ok =
                     case min of
                       NONE => true
                     | SOME (q, strict) => if strict then p > q else p >= q
                 in
                   if ok then
                     let val (r, k) = expr (SOME (p, a = LEFT)) (j + 1)
                     in climb min (App (f, [l, r])) k
                     end
                   else (l, j)
                 end)
        | _ => (l, j)
      fun sided sep what i =
        let val (l, j) = expr NONE i
        in
          if tok j = sep then
            let val (r, k) = expr NONE (j + 1)
            in ((l, r), k)
            end
          else fail j what
        end
      fun whole (x, j) = if tok j = TEnd then x else fail j "unexpected input after the end"
      fun skip i = if tok i = TSep then skip (i + 1) else i
      fun rulesFrom i acc =
        let val i = skip i
        in
          if tok i = TEnd then List.rev acc
          else
            let val (r, j) = sided TArrow "expected ->" i
            in
              if tok j = TSep orelse tok j = TEnd then rulesFrom j (r :: acc)
              else fail j "expected ; or a line end"
            end
        end
    in
      {term = fn () => whole (expr NONE 0),
       rule = fn () => whole (sided TArrow "expected ->" 0),
       equation = fn () => whole (sided TEq "expected =" 0),
       rules = fn () => rulesFrom 0 []}
    end

  fun parsed f = Parsed (f ()) handle ParseFail (off, msg) => ParseError {offset = off, message = msg}

  fun parseTermWith syn s = parsed (fn () => #term (parseUsing syn false s) ())
  fun parseRuleWith syn s = parsed (fn () => #rule (parseUsing syn false s) ())
  fun parseEquationWith syn s = parsed (fn () => #equation (parseUsing syn false s) ())
  fun parseRulesWith syn s = parsed (fn () => #rules (parseUsing syn true s) ())

  fun plain p = case p of Parsed x => SOME x | ParseError _ => NONE
  fun parseTerm vs s = plain (parseTermWith {vars = vs, infixes = []} s)
  fun parseRule vs s = plain (parseRuleWith {vars = vs, infixes = []} s)
  fun parseEquation vs s = plain (parseEquationWith {vars = vs, infixes = []} s)
  fun parseRules vs s = plain (parseRulesWith {vars = vs, infixes = []} s)
end
