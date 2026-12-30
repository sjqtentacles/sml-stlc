(*  test.sml — comprehensive test suite for sml-stlc
    Written BEFORE the implementation (TDD).

    Covers:
      1. Printing: tyToString / termToString determinism
      2. tyEq structural equality
      3. termEq alpha-equivalence
      4. freeVars (sorted, de-duplicated, binder scoping)
      5. Typing of combinators (Engine A: infer / check)
      6. infer vs inferW agreement (principalType) on a corpus
      7. Ill-typed terms rejected (infer = NONE)
      8. Normalization: normSmall vs normNbE (normalize) on a corpus
      9. Curry-Howard bridge (the flagship): typeToProp / termToProof / proves
*)

structure Tests =
struct
  open Harness

  (* ------------------------------------------------------------------ shorthands *)
  open Stlc

  (* `open Stlc` brings Stlc.check into scope; restore the harness's check. *)
  val check = Harness.check

  val A = Base "A"
  val B = Base "B"
  val C = Base "C"

  (* combinators *)
  val tI = Lam ("x", A, V "x")
  val tK = Lam ("x", A, Lam ("y", B, V "x"))
  val tS =
    Lam ("x", Arr (A, Arr (B, C)),
      Lam ("y", Arr (A, B),
        Lam ("z", A,
          App (App (V "x", V "z"), App (V "y", V "z")))))
  val tFstPair = Lam ("p", Prod (A, B), Fst (V "p"))

  fun tyOpt NONE = "NONE"
    | tyOpt (SOME t) = "SOME " ^ tyToString t

  (* ------------------------------------------------------------------ 1. printing *)
  fun testPrinting () =
  ( section "Printing"
  ; check "tvar"      (tyToString (TVar "a")          = "a")
  ; check "base"      (tyToString (Base "A")          = "A")
  ; check "unit"      (tyToString Unit                = "unit")
  ; check "arr"       (tyToString (Arr (A, B))        = "(A -> B)")
  ; check "prod"      (tyToString (Prod (A, B))       = "(A * B)")
  ; check "sum"       (tyToString (Sum (A, B))        = "(A + B)")
  ; check "arr nest"  (tyToString (Arr (A, Arr (B, C))) = "(A -> (B -> C))")
  ; check "term V"    (termToString (V "x")           = "x")
  ; check "term TT"   (termToString TT                = "()")
  ; check "term lam det"
      (termToString tI = termToString (Lam ("x", A, V "x")))
  ; check "term app det"
      (termToString (App (tI, TT)) = termToString (App (Lam ("x", A, V "x"), TT)))
  )

  (* ------------------------------------------------------------------ 2. tyEq *)
  fun testTyEq () =
  ( section "tyEq"
  ; check "refl base"  (tyEq A A)
  ; check "refl arr"   (tyEq (Arr (A, B)) (Arr (A, B)))
  ; check "neg base"   (not (tyEq A B))
  ; check "neg arr"    (not (tyEq (Arr (A, B)) (Arr (B, A))))
  ; check "prod"       (tyEq (Prod (A, B)) (Prod (A, B)))
  ; check "sum neg"    (not (tyEq (Sum (A, B)) (Prod (A, B))))
  ; check "tvar eq"    (tyEq (TVar "a") (TVar "a"))
  ; check "tvar neq"   (not (tyEq (TVar "a") (TVar "b")))
  )

  (* ------------------------------------------------------------------ 3. termEq (alpha) *)
  fun testTermEq () =
  ( section "termEq (alpha-equivalence)"
  ; check "var"        (termEq (V "x") (V "x"))
  ; check "var neg"    (not (termEq (V "x") (V "y")))
  ; check "alpha id"   (termEq (Lam ("x", A, V "x")) (Lam ("y", A, V "y")))
  ; check "alpha K"
      (termEq (Lam ("x", A, Lam ("y", B, V "x")))
              (Lam ("a", A, Lam ("b", B, V "a"))))
  ; check "alpha neg (free differs)"
      (not (termEq (Lam ("x", A, V "z")) (Lam ("x", A, V "w"))))
  ; check "alpha capture-respect"
      (not (termEq (Lam ("x", A, Lam ("y", B, V "x")))
                   (Lam ("x", A, Lam ("y", B, V "y")))))
  ; check "ty in lam matters"
      (not (termEq (Lam ("x", A, V "x")) (Lam ("x", B, V "x"))))
  ; check "pair"
      (termEq (Pair (V "x", TT)) (Pair (V "x", TT)))
  ; check "app"
      (termEq (App (tI, TT)) (App (Lam ("q", A, V "q"), TT)))
  )

  (* ------------------------------------------------------------------ 4. freeVars *)
  fun testFreeVars () =
  ( section "freeVars"
  ; checkStringList "single"      (["x"], freeVars (V "x"))
  ; checkStringList "lam binds"   ([], freeVars (Lam ("x", A, V "x")))
  ; checkStringList "lam free"    (["y"], freeVars (Lam ("x", A, V "y")))
  ; checkStringList "app sorted"  (["a","b"], freeVars (App (V "b", V "a")))
  ; checkStringList "dedup"       (["x"], freeVars (App (V "x", V "x")))
  ; checkStringList "case binds"
      ([], freeVars (Case (Inl (TT, Unit), "x", V "x", "y", V "y")))
  ; checkStringList "case free"
      (["z"], freeVars (Case (V "z", "x", V "x", "y", V "y")))
  ; checkStringList "pair"        (["a","b"], freeVars (Pair (V "a", V "b")))
  ; checkStringList "nested sorted"
      (["m","z"], freeVars (App (V "z", Lam ("x", A, App (V "x", V "m")))))
  )

  (* ------------------------------------------------------------------ 5. typing (Engine A) *)
  fun testTyping () =
  ( section "Typing (Engine A: infer / check)"
  ; (case infer [] tI of
        SOME t => check "I : A->A" (tyEq t (Arr (A, A)))
      | NONE => check "I : A->A" false)
  ; (case infer [] tK of
        SOME t => check "K : A->B->A" (tyEq t (Arr (A, Arr (B, A))))
      | NONE => check "K : A->B->A" false)
  ; (case infer [] tS of
        SOME t => check "S : its type"
          (tyEq t (Arr (Arr (A, Arr (B, C)),
                        Arr (Arr (A, B), Arr (A, C)))))
      | NONE => check "S : its type" false)
  ; (case infer [] tFstPair of
        SOME t => check "fst-pair : (A*B)->A" (tyEq t (Arr (Prod (A, B), A)))
      | NONE => check "fst-pair : (A*B)->A" false)
  ; check "TT : unit"  (case infer [] TT of SOME Unit => true | _ => false)
  ; check "pair type"
      (case infer [] (Pair (TT, TT)) of SOME (Prod (Unit, Unit)) => true | _ => false)
  ; check "inl type"
      (case infer [] (Inl (TT, A)) of SOME (Sum (Unit, t)) => tyEq t A | _ => false)
  ; check "inr type"
      (case infer [] (Inr (A, TT)) of SOME (Sum (t, Unit)) => tyEq t A | _ => false)
  ; check "snd"
      (case infer [] (Lam ("p", Prod (A, B), Snd (V "p"))) of
          SOME t => tyEq t (Arr (Prod (A, B), B)) | _ => false)
  ; check "case"
      (case infer [] (Lam ("s", Sum (A, A), Case (V "s", "x", V "x", "y", V "y"))) of
          SOME t => tyEq t (Arr (Sum (A, A), A)) | _ => false)
  ; check "check true"  (check' [] tI (Arr (A, A)))
  ; check "check false" (not (check' [] tI (Arr (A, B))))
  )
  and check' ctx e t = Stlc.check ctx e t

  (* ------------------------------------------------------------------ 6. principalType agreement *)
  fun sameUpToRenaming t1 t2 =
    (* both engines canonicalize tvars; here closed combinators have base
       types, so structural tyEq after both succeed. *)
    tyEq t1 t2

  fun agreeOn name term =
    case (infer [] term, inferW [] term) of
        (SOME a, SOME b) =>
          (case principalType term of
               SOME _ => check name true
             | NONE => check name false)
      | (NONE, NONE) =>
          (case principalType term of
               NONE => check name true
             | SOME t => check name false)
      | _ => check name false

  fun rigidOn name term =
    checkString name (tyOpt (infer [] term) ^ ", " ^ tyOpt (infer [] term),
                      tyOpt (inferWRigid [] term) ^ ", "
                      ^ (tyOpt (principalType term) handle Disagree m => m))

  fun testPrincipal () =
  ( section "principalType (infer == inferW)"
  ; agreeOn "I" tI
  ; agreeOn "K" tK
  ; agreeOn "S" tS
  ; agreeOn "fst-pair" tFstPair
  ; agreeOn "TT" TT
  ; agreeOn "pair" (Pair (TT, TT))
  ; agreeOn "app I TT" (App (tI, TT))
  ; agreeOn "ill App(TT,TT)" (App (TT, TT))
  ; agreeOn "ill Fst(TT)" (Fst TT)
  ; agreeOn "snd-pair" (Lam ("p", Prod (A, B), Snd (V "p")))
  ; agreeOn "case" (Lam ("s", Sum (A, A), Case (V "s", "x", V "x", "y", V "y")))
  ; (case principalType tI of
        SOME _ => check "principalType I defined" true
      | NONE => check "principalType I defined" false)
  (* type variables are rigid to [infer], [inferWRigid] and [principalType] *)
  ; rigidOn "ill App(I_a, TT)" (App (Lam ("x", TVar "a", V "x"), TT))
  ; rigidOn "ill App(I_a, y : b)"
      (Lam ("y", TVar "b", App (Lam ("x", TVar "a", V "x"), V "y")))
  ; rigidOn "App(I_a, y : a)"
      (Lam ("y", TVar "a", App (Lam ("x", TVar "a", V "x"), V "y")))
  ; rigidOn "ill case branches a, b"
      (Lam ("s", Sum (TVar "a", TVar "b"), Case (V "s", "x", V "x", "y", V "y")))
  ; checkString "inferWRigid keeps context type variables"
      ("SOME (b * A)", tyOpt (inferWRigid [("x", TVar "b"), ("y", A)] (Pair (V "x", V "y"))))
  ; checkString "TVar and Base of one name stay distinct"
      ("NONE", tyOpt (inferWRigid [("y", Base "a")] (App (Lam ("x", TVar "a", V "x"), V "y"))))
  (* and holes to [inferW], whose result has them renamed *)
  ; checkString "inferW instantiates a type variable"
      ("SOME unit", tyOpt (inferW [] (App (Lam ("x", TVar "a", V "x"), TT))))
  ; checkString "inferW renames type variables"
      ("SOME (a0 * A)", tyOpt (inferW [("x", TVar "b"), ("y", A)] (Pair (V "x", V "y"))))
  )

  (* ------------------------------------------------------------------ 7. ill-typed *)
  fun rejected name term =
    case infer [] term of
        NONE => check name true
      | SOME t => check name false

  fun testIllTyped () =
  ( section "Ill-typed terms rejected"
  ; rejected "App(TT,TT)"      (App (TT, TT))
  ; rejected "Fst(TT)"         (Fst TT)
  ; rejected "Snd(TT)"         (Snd TT)
  ; rejected "App(I, TT) mismatch"
      (App (Lam ("x", B, V "x"), Inl (TT, A)))  (* arg : Sum, dom : B *)
  ; rejected "free var"        (V "x")
  ; rejected "App(I, wrong arg)"
      (App (Lam ("x", A, V "x"), TT))           (* dom A, arg unit *)
  ; rejected "case branch mismatch"
      (Lam ("s", Sum (A, B), Case (V "s", "x", V "x", "y", V "y")))
  ; check "check rejects ill" (not (Stlc.check [] (App (TT, TT)) Unit))
  )

  (* ------------------------------------------------------------------ 8. normalization *)
  fun normIs name term expected =
    let val nf = normalize term  (* cross-checks normSmall vs normNbE *)
    in check name (termEq nf expected)
    end

  (* as normIs, but an exception is a failure *)
  fun openIs name term expected =
    check name (termEq (normalize term) expected handle _ => false)

  val omega =
    let val w = Lam ("x", Unit, App (V "x", V "x")) in App (w, w) end
  (* n nested doublings of the identity on unit *)
  fun slow n =
    let
      val u = Arr (Unit, Unit)
      val twice = Lam ("f", u, Lam ("x", Unit, App (V "f", App (V "f", V "x"))))
      fun nest 0 = Lam ("x", Unit, V "x")
        | nest k = App (twice, nest (k - 1))
    in App (nest n, TT) end
  val twoSteps = App (tI, App (tI, TT))
  fun diverges f = (ignore (f ()); false) handle Diverge => true

  fun testNormalize () =
  ( section "Normalization (normSmall == normNbE)"
  ; normIs "App(I,TT)" (App (tI, TT)) TT
  ; normIs "App(App(K,TT),Pair(TT,TT))"
      (App (App (Lam ("x", Unit, Lam ("y", Prod (Unit, Unit), V "x")), TT),
            Pair (TT, TT)))
      TT
  ; normIs "Fst(Pair(TT, App(I,TT)))"
      (Fst (Pair (TT, App (tI, TT)))) TT
  ; normIs "Snd(Pair(App(I,TT), TT))"
      (Snd (Pair (App (tI, TT), TT))) TT
  ; normIs "Case Inl"
      (Case (Inl (TT, Unit), "x", V "x", "y", V "y")) TT
  ; normIs "Case Inr"
      (Case (Inr (Unit, TT), "x", V "x", "y", V "y")) TT
  ; normIs "SKK = I-ish (applied to TT)"
      (* S K K v  reduces to  v  for v = TT, with appropriate base types.
         Use unit everywhere so it is well typed. *)
      (let
         val U = Unit
         val Kuu = Lam ("x", U, Lam ("y", U, V "x"))
         val Kuf = Lam ("x", U, Lam ("y", Arr (U, U), V "x"))
         val S' =
           Lam ("x", Arr (U, Arr (U, U)),
             Lam ("y", Arr (U, U),
               Lam ("z", U,
                 App (App (V "x", V "z"), App (V "y", V "z")))))
       in App (App (App (S', Kuf), Kuu), TT) end)
      TT
  ; normIs "nested beta"
      (App (Lam ("x", Unit, App (Lam ("y", Unit, V "y"), V "x")), TT)) TT
  ; check "step normal => NONE" (case step TT of NONE => true | _ => false)
  ; check "normSmall already-normal" (termEq (normSmall TT) TT)
  ; check "normNbE already-normal" (termEq (normNbE TT) TT)
  (* open terms *)
  ; openIs "free variable" (V "x") (V "x")
  ; openIs "beta to a free variable" (App (Lam ("x", A, V "x"), V "y")) (V "y")
  ; openIs "free variable under a binder of the same name"
      (App (Lam ("y", A, Lam ("x", A, V "y")), V "x")) (Lam ("z", A, V "x"))
  ; openIs "free variable spelled like a generated name"
      (App (Lam ("y", A, Lam ("x", A, Pair (V "y", V "x"))), V "x#0"))
      (Lam ("z", A, Pair (V "x#0", V "z")))
  ; openIs "stuck case"
      (Case (V "s", "x", App (tI, V "x"), "y", V "k"))
      (Case (V "s", "x", V "x", "y", V "k"))
  (* untypable terms without a normal form *)
  ; check "normSmall raises Diverge" (diverges (fn () => normSmall omega))
  ; check "normalize raises Diverge" (diverges (fn () => normalize omega))
  ; check "normalize raises Diverge on a discarded argument"
      (diverges (fn () => normalize (App (Lam ("x", Unit, TT), omega))))
  (* typable, but evaluating the discarded argument takes 2^20 beta steps *)
  ; openIs "discarded argument with a long evaluation"
      (App (Lam ("d", Unit, TT), slow 20)) TT
  ; check "normSmallBounded: limit reached"
      (case normSmallBounded 1 twoSteps of NONE => true | SOME _ => false)
  ; check "normSmallBounded: exactly enough steps"
      (case normSmallBounded 2 twoSteps of SOME t => termEq t TT | NONE => false)
  ; check "normSmallBounded: normal term, no steps"
      (case normSmallBounded 0 TT of SOME t => termEq t TT | NONE => false)
  )

  (* ------------------------------------------------------------------ 9. Curry-Howard bridge *)
  fun testBridge () =
  ( section "Curry-Howard bridge (flagship)"
  (* typeToProp mappings *)
  ; check "typeToProp Unit"  (Proof.propEq (typeToProp Unit) Logic.TrueP)
  ; check "typeToProp Base"  (Proof.propEq (typeToProp (Base "A")) (Logic.Var "A"))
  ; check "typeToProp Arr"
      (Proof.propEq (typeToProp (Arr (A, B))) (Logic.Imp (Logic.Var "A", Logic.Var "B")))
  ; check "typeToProp Prod"
      (Proof.propEq (typeToProp (Prod (A, B))) (Logic.And (Logic.Var "A", Logic.Var "B")))
  ; checkRaises "typeToProp Sum raises" (fn () => typeToProp (Sum (A, B)))
  (* termToProof produces valid closed proofs *)
  ; check "termToProof I is theorem of A->A"
      (Proof.isTheorem (termToProof tI) (typeToProp (Arr (A, A))))
  ; check "termToProof I has no open assumptions"
      (case Proof.infer (termToProof tI) of ([], _) => true | _ => false)
  ; check "termToProof K is theorem"
      (Proof.isTheorem (termToProof tK) (typeToProp (Arr (A, Arr (B, A)))))
  ; check "termToProof S is theorem"
      (Proof.isTheorem (termToProof tS)
        (typeToProp (Arr (Arr (A, Arr (B, C)),
                          Arr (Arr (A, B), Arr (A, C))))))
  ; check "termToProof fst-pair is theorem"
      (Proof.isTheorem (termToProof tFstPair)
        (typeToProp (Arr (Prod (A, B), A))))
  (* proves convenience *)
  ; check "proves I"  (proves tI (Arr (A, A)))
  ; check "proves K"  (proves tK (Arr (A, Arr (B, A))))
  ; check "proves S"  (proves tS (Arr (Arr (A, Arr (B, C)),
                                       Arr (Arr (A, B), Arr (A, C)))))
  ; check "proves fst-pair" (proves tFstPair (Arr (Prod (A, B), A)))
  ; check "proves snd-pair"
      (proves (Lam ("p", Prod (A, B), Snd (V "p"))) (Arr (Prod (A, B), B)))
  ; check "proves pair-intro"
      (proves (Lam ("a", A, Lam ("b", B, Pair (V "a", V "b"))))
              (Arr (A, Arr (B, Prod (A, B)))))
  ; check "proves TT : unit"  (proves TT Unit)
  ; check "proves wrong type = false"
      (not (proves tI (Arr (A, B))))
  (* Sum is out of bridge scope *)
  ; checkRaises "termToProof on Sum raises"
      (fn () => termToProof (Lam ("e", A, Inl (V "e", B))))
  ; checkRaises "termToProof on ill-typed raises Type"
      (fn () => termToProof (App (TT, TT)))
  (* cross-check with Logic.isTautology on the proposition *)
  ; check "typeToProp(A->A) is tautology"
      (Logic.isTautology (typeToProp (Arr (A, A))))
  ; check "typeToProp(K type) is tautology"
      (Logic.isTautology (typeToProp (Arr (A, Arr (B, A)))))
  ; check "typeToProp(S type) is tautology"
      (Logic.isTautology
        (typeToProp (Arr (Arr (A, Arr (B, C)),
                          Arr (Arr (A, B), Arr (A, C))))))
  )

  (* ------------------------------------------------------------------ run *)
  fun runAll () =
  ( reset ()
  ; testPrinting ()
  ; testTyEq ()
  ; testTermEq ()
  ; testFreeVars ()
  ; testTyping ()
  ; testPrincipal ()
  ; testIllTyped ()
  ; testNormalize ()
  ; testBridge ()
  ; Harness.run () )

  val run = runAll
end
