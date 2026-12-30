(* stlc.sig

   The simply-typed lambda calculus (with products and unit) in pure Standard
   ML, plus a Curry-Howard bridge to the vendored sml-proof natural-deduction
   checker.  Two independent type engines and two independent normalizers,
   which must agree:

     - typing: a bidirectional checker vs. constraint-based (Algorithm-W-style)
       inference using Rewrite.unify;
     - normalization: small-step beta/eta vs. normalization by evaluation
       (NbE).

   TYPES
   -----
       ty  ::=  TVar a            type variable (for inference)
             |  Base b            an (uninterpreted) base type constant
             |  Unit              the unit type        (~ propositional True)
             |  Arr (t1, t2)      function type        (~ implication)
             |  Prod (t1, t2)     product type         (~ conjunction)
             |  Sum (t1, t2)      sum type             (~ disjunction)

   TERMS
   -----
       term ::= V x                  variable
             |  Lam (x, ty, body)    typed abstraction
             |  App (f, a)           application
             |  TT                   unit value
             |  Pair (a, b)          pair
             |  Fst e | Snd e        projections
             |  Inl (e, ty) | Inr (ty, e)  sum injections (other type annotated)
             |  Case (e, x, l, y, r) case analysis

   CURRY-HOWARD BRIDGE
   -------------------
   Restricted to the {Arr, Prod, Unit} fragment (intuitionistic implication,
   conjunction and truth), which maps cleanly onto sml-proof's ImpI/ImpE,
   AndI/AndE1/AndE2 and TrueI.  A closed, well-typed term over that fragment
   elaborates to a valid `Proof.proof` deriving `typeToProp` of its type, which
   `Proof.isTheorem` confirms.  Sums are supported for typing and evaluation
   but are out of bridge scope (the bridge raises `BridgeScope` on Sum types).

   DETERMINISM
   -----------
   No FFI, threads, clock or randomness.  De Bruijn indices are used internally
   for capture-avoidance; fresh type-variable names use a fixed counter scheme.
   Same inputs -> same outputs under MLton and Poly/ML.
*)

signature STLC =
sig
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
    | Inl  of term * ty       (* Inl e : Sum(tyOf e, ty) *)
    | Inr  of ty * term       (* Inr (ty, e) : Sum(ty, tyOf e) *)
    | Case of term * string * term * string * term

  exception Type of string
  exception Parse of string

  (* ------------------------------------------------------------------ printing *)
  val tyToString   : ty -> string
  val termToString : term -> string
  val tyEq         : ty -> ty -> bool
  val termEq       : term -> term -> bool   (* alpha-equivalence *)

  (* sorted, de-duplicated free term variables *)
  val freeVars : term -> string list

  (* ------------------------------------------------------------------ typing *)
  type ctx = (string * ty) list

  (* Engine A: bidirectional checker. *)
  val check  : ctx -> term -> ty -> bool
  val infer  : ctx -> term -> ty option        (* synthesised type *)

  (* Engine B: constraint-based inference (Algorithm-W style, via Rewrite.unify).
     Returns the principal type with type variables canonicalised (a0, a1, ...).
     Type variables in annotations and in the context are holes that may be
     instantiated, so it accepts some terms that [infer] rejects. *)
  val inferW : ctx -> term -> ty option

  (* the same engine with those type variables rigid, as they are to [infer]:
     they keep their names and are never instantiated. *)
  val inferWRigid : ctx -> term -> ty option

  (* the flagship cross-check: on a closed term [infer] and [inferWRigid]
     agree; raises Disagree if not. *)
  exception Disagree of string
  val principalType : term -> ty option

  (* ------------------------------------------------------------------ evaluation *)
  (* one beta/eta step (leftmost-outermost), NONE if normal. *)
  val step     : term -> term option
  (* raised when a normalizer gives up before reaching a normal form. *)
  exception Diverge
  (* small-step normalization (Engine A); raises Diverge after 100000 steps. *)
  val normSmall : term -> term
  (* the same with a chosen step limit: NONE if the term is not normal by then. *)
  val normSmallBounded : int -> term -> term option
  (* normalization by evaluation (Engine B). Free variables are allowed. There
     is no step limit, so it may not return on a term that is not well-typed. *)
  val normNbE   : term -> term
  (* the cross-check: both normalizers agree on well-typed terms, open or
     closed. Raises Diverge if either gives up. *)
  val normalize : term -> term

  (* ------------------------------------------------------------------ Curry-Howard *)
  type prop = Logic.prop

  (* map a type in the {Arr,Prod,Unit,Base} fragment to a proposition.
     Base/TVar names become propositional variables; Unit -> TrueP;
     Arr -> Imp; Prod -> And.  Raises BridgeScope on Sum. *)
  exception BridgeScope of string
  val typeToProp : ty -> prop

  (* elaborate a closed, well-typed term over the {Arr,Prod,Unit} fragment to a
     natural-deduction proof of `typeToProp (typeof term)`.  Raises Type if not
     well-typed, BridgeScope if it uses sums. *)
  val termToProof : term -> Proof.proof

  (* convenience: is `term` a closed proof of `typeToProp ty` (checked via
     Proof.isTheorem)? *)
  val proves : term -> ty -> bool
end
