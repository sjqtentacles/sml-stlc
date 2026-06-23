(* examples/demo.sml — sml-stlc demonstration *)

val () =
let
  val line = String.implode (List.tabulate (60, fn _ => #"-"))
  fun section s = print (line ^ "\n" ^ s ^ "\n" ^ line ^ "\n")
  fun pr s = print (s ^ "\n")

  open Stlc

  val A = Base "A" and B = Base "B" and C = Base "C"

  (* combinators *)
  val tI = Lam ("x", A, V "x")
  val tK = Lam ("x", A, Lam ("y", B, V "x"))
  val tS =
    Lam ("x", Arr (A, Arr (B, C)),
      Lam ("y", Arr (A, B),
        Lam ("z", A,
          App (App (V "x", V "z"), App (V "y", V "z")))))
  val tFst = Lam ("p", Prod (A, B), Fst (V "p"))

  fun showTy NONE = "ill-typed"
    | showTy (SOME t) = tyToString t

  fun boolStr b = if b then "true" else "false"
in

  (* ------------------------------------------------------------------ *)
  section "1. Bidirectional typing (Engine A: infer)"
  ; pr ("  I = \\x:A. x")
  ; pr ("    : " ^ showTy (infer [] tI))
  ; pr ("  K = \\x:A. \\y:B. x")
  ; pr ("    : " ^ showTy (infer [] tK))
  ; pr ("  S = \\x:A->B->C. \\y:A->B. \\z:A. (x z) (y z)")
  ; pr ("    : " ^ showTy (infer [] tS))
  ; pr ("  fst = \\p:(A*B). fst p")
  ; pr ("    : " ^ showTy (infer [] tFst))

  (* ------------------------------------------------------------------ *)
  ; section "2. principalType: both engines agree"
  ; List.app (fn (nm, tm) =>
      pr ("  " ^ nm ^ " : " ^ showTy (principalType tm)))
      [ ("I", tI), ("K", tK), ("S", tS), ("fst", tFst) ]

  (* ------------------------------------------------------------------ *)
  ; section "3. Normalization (small-step == NbE)"
  ; let
      val terms =
        [ ("(\\x:A.x) ()-as-unit", App (Lam ("x", Unit, V "x"), TT))
        , ("(K () <(),()>)",
           App (App (Lam ("x", Unit, Lam ("y", Prod (Unit, Unit), V "x")), TT),
                Pair (TT, TT)))
        , ("fst <(), (\\x:U.x) ()>",
           Fst (Pair (TT, App (Lam ("x", Unit, V "x"), TT))))
        , ("case inl () of ...",
           Case (Inl (TT, Unit), "u", V "u", "v", V "v")) ]
    in List.app (fn (nm, tm) =>
         pr ("  " ^ nm ^ "  ~>  " ^ termToString (normalize tm)))
         terms
    end

  (* ------------------------------------------------------------------ *)
  ; section "4. Curry-Howard bridge to sml-proof"
  ; let
      fun bridge nm tm ty =
        let
          val p   = termToProof tm
          val seq = Proof.sequentToString p
          val thm = Proof.isTheorem p (typeToProp ty)
        in
          pr ("  " ^ nm ^ " : " ^ tyToString ty)
          ; pr ("    prop      : " ^ Logic.pretty (typeToProp ty))
          ; pr ("    derivation: " ^ seq)
          ; pr ("    isTheorem : " ^ boolStr thm
                ^ "   tautology: " ^ boolStr (Logic.isTautology (typeToProp ty)))
        end
    in
      bridge "I" tI (Arr (A, A))
      ; bridge "K" tK (Arr (A, Arr (B, A)))
      ; bridge "fst" tFst (Arr (Prod (A, B), A))
    end

  (* ------------------------------------------------------------------ *)
  ; section "5. proves: term is a constructive proof of its type"
  ; List.app (fn (nm, tm, ty) =>
      pr ("  proves " ^ nm ^ " (" ^ tyToString ty ^ ") = " ^ boolStr (proves tm ty)))
      [ ("I", tI, Arr (A, A))
      , ("K", tK, Arr (A, Arr (B, A)))
      , ("S", tS, Arr (Arr (A, Arr (B, C)), Arr (Arr (A, B), Arr (A, C))))
      , ("fst", tFst, Arr (Prod (A, B), A)) ]

  (* ------------------------------------------------------------------ *)
  ; section "Done."

end
