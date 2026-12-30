# sml-stlc

[![CI](https://github.com/sjqtentacles/sml-stlc/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-stlc/actions/workflows/ci.yml)

The **simply-typed lambda calculus** (with unit, products and sums) in pure
Standard ML, plus a **Curry-Howard bridge** that elaborates well-typed terms
into natural-deduction derivations checked by the vendored
[`sml-proof`](https://github.com/sjqtentacles/sml-proof) library.

Two independent type engines and two independent normalizers cross-check one
another on every term:

- **typing**: a bidirectional checker (`infer`/`check`) vs. constraint-based
  (Algorithm-W-style) inference (`inferW`, `inferWRigid`) using `Rewrite.unify`
  from the vendored [`sml-rewrite`](https://github.com/sjqtentacles/sml-rewrite);
  `infer` and `inferWRigid` must agree (`principalType`).
- **normalization**: leftmost-outermost small-step beta/projection reduction
  (`normSmall`) vs. normalization by evaluation (`normNbE`); they must produce
  alpha-equal normal forms (`normalize`).

The Curry-Howard bridge restricts to the `{Arr, Prod, Unit}` fragment
(intuitionistic implication, conjunction and truth), which maps cleanly onto
sml-proof's `ImpI`/`ImpE`, `AndI`/`AndE1`/`AndE2` and `TrueI`. A closed,
well-typed term over that fragment elaborates to a valid `Proof.proof` deriving
`typeToProp` of its type, confirmed by `Proof.isTheorem`. Sums are supported
for typing and evaluation but are out of bridge scope.

No FFI, no threads, no clock, no randomness: deterministic and byte-identical
under **MLton** and **Poly/ML**.

## Types

```sml
datatype ty =
    TVar of string          (* type variable (for inference)       *)
  | Base of string          (* uninterpreted base type constant    *)
  | Unit                    (* unit type        (~ propositional 1) *)
  | Arr  of ty * ty         (* function type    (~ implication)     *)
  | Prod of ty * ty         (* product type     (~ conjunction)     *)
  | Sum  of ty * ty         (* sum type         (~ disjunction)     *)

datatype term =
    V    of string                              (* variable          *)
  | Lam  of string * ty * term                  (* typed abstraction *)
  | App  of term * term                         (* application       *)
  | TT                                          (* unit value        *)
  | Pair of term * term                         (* pair              *)
  | Fst  of term | Snd of term                  (* projections       *)
  | Inl  of term * ty | Inr of ty * term        (* sum injections    *)
  | Case of term * string * term * string * term(* case analysis     *)
```

## API

```sml
structure Stlc : sig
  datatype ty = TVar of string | Base of string | Unit
    | Arr of ty * ty | Prod of ty * ty | Sum of ty * ty
  datatype term = V of string | Lam of string * ty * term | App of term * term
    | TT | Pair of term * term | Fst of term | Snd of term
    | Inl of term * ty | Inr of ty * term
    | Case of term * string * term * string * term

  exception Type of string
  exception Parse of string
  exception Disagree of string
  exception BridgeScope of string
  exception Diverge

  (* printing & equality *)
  val tyToString   : ty -> string
  val termToString : term -> string
  val tyEq         : ty -> ty -> bool
  val termEq       : term -> term -> bool   (* alpha-equivalence *)
  val freeVars     : term -> string list    (* sorted, de-duplicated *)

  (* typing *)
  type ctx = (string * ty) list
  val check  : ctx -> term -> ty -> bool
  val infer  : ctx -> term -> ty option     (* Engine A: bidirectional *)
  val inferW : ctx -> term -> ty option      (* Engine B: Algorithm-W   *)
  val inferWRigid : ctx -> term -> ty option (* the same, rigid TVars   *)
  val principalType : term -> ty option      (* both engines must agree *)

  (* evaluation *)
  val step      : term -> term option         (* one beta/projection step *)
  val normSmall : term -> term                 (* Engine A: small-step *)
  val normSmallBounded : int -> term -> term option   (* step limit    *)
  val normNbE   : term -> term                 (* Engine B: NbE        *)
  val normalize : term -> term                 (* both must agree      *)

  (* Curry-Howard bridge to sml-proof *)
  type prop = Logic.prop
  val typeToProp  : ty -> prop                 (* raises BridgeScope on Sum *)
  val termToProof : term -> Proof.proof        (* raises Type / BridgeScope *)
  val proves      : term -> ty -> bool
end
```

`infer` returns `NONE` on type errors (it never raises). `inferW` returns the
principal type with type variables canonicalised to `a0, a1, ...`; it treats
type variables in annotations and in the context as holes, so it accepts
`(\x:a. x) ()`, which `infer` rejects. `inferWRigid` is the same engine with
those variables rigid, as they are to `infer`: names are kept and never solved.
`principalType` runs `infer` and `inferWRigid` and raises `Disagree` if they
disagree.
`normalize` runs both normalizers, on open or closed terms, and raises
`Disagree` if they disagree. Untypable terms may have no normal form:
`normSmall` (after 100000 steps) and `normalize` then raise `Diverge`,
`normSmallBounded` returns `NONE`, and `normNbE`, which has no limit, may not
return.

## Example

```sml
val I = Stlc.Lam ("x", Stlc.Base "A", Stlc.V "x")
val SOME t = Stlc.infer [] I          (* t = Arr (Base "A", Base "A") *)
val true   = Stlc.proves I (Stlc.Arr (Stlc.Base "A", Stlc.Base "A"))

(* the identity term IS a constructive proof of A -> A *)
val p = Stlc.termToProof I            (* Proof.ImpI (Var "A", Assume (Var "A")) *)
val true = Proof.isTheorem p (Stlc.typeToProp (Stlc.Arr (Stlc.Base "A", Stlc.Base "A")))
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
------------------------------------------------------------
1. Bidirectional typing (Engine A: infer)
------------------------------------------------------------
  I = \x:A. x
    : (A -> A)
  K = \x:A. \y:B. x
    : (A -> (B -> A))
  S = \x:A->B->C. \y:A->B. \z:A. (x z) (y z)
    : ((A -> (B -> C)) -> ((A -> B) -> (A -> C)))
  fst = \p:(A*B). fst p
    : ((A * B) -> A)
------------------------------------------------------------
2. principalType: both engines agree
------------------------------------------------------------
  I : (A -> A)
  K : (A -> (B -> A))
  S : ((A -> (B -> C)) -> ((A -> B) -> (A -> C)))
  fst : ((A * B) -> A)
------------------------------------------------------------
3. Normalization (small-step == NbE)
------------------------------------------------------------
  (\x:A.x) ()-as-unit  ~>  ()
  (K () <(),()>)  ~>  ()
  fst <(), (\x:U.x) ()>  ~>  ()
  case inl () of ...  ~>  ()
------------------------------------------------------------
4. Curry-Howard bridge to sml-proof
------------------------------------------------------------
  I : (A -> A)
    prop      : A -> A
    derivation: |- A -> A
    isTheorem : true   tautology: true
  K : (A -> (B -> A))
    prop      : A -> B -> A
    derivation: |- A -> B -> A
    isTheorem : true   tautology: true
  fst : ((A * B) -> A)
    prop      : A & B -> A
    derivation: |- A & B -> A
    isTheorem : true   tautology: true
------------------------------------------------------------
5. proves: term is a constructive proof of its type
------------------------------------------------------------
  proves I ((A -> A)) = true
  proves K ((A -> (B -> A))) = true
  proves S (((A -> (B -> C)) -> ((A -> B) -> (A -> C)))) = true
  proves fst (((A * B) -> A)) = true
------------------------------------------------------------
Done.
------------------------------------------------------------
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-stlc
smlpkg sync
```

`sml-stlc` vendors `sml-proof`, `sml-logic` and `sml-rewrite` under
`lib/github.com/sjqtentacles/` (byte-identical copies of the upstream
libraries). Reference `lib/github.com/sjqtentacles/sml-stlc/stlc.mlb` from your
own `.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild`
(Poly/ML).

## Layout

```
sml.pkg                                      smlpkg manifest (requires sml-proof, sml-rewrite)
Makefile                                     MLton + Poly/ML targets
.github/workflows/ci.yml                     CI: MLton + Poly/ML
lib/github.com/sjqtentacles/
  sml-stlc/    stlc.sig stlc.sml sources.mlb stlc.mlb
  sml-proof/   vendored natural-deduction checker
  sml-logic/   vendored propositional-logic toolkit
  sml-rewrite/ vendored term-rewriting library (unification)
examples/
  demo.sml      typing, normalization, Curry-Howard bridge
test/
  harness.sml / test.sml                     103 reference checks
  entry.sml / main.sml
tools/polybuild                              Poly/ML build wrapper
```

## Tests

123 deterministic checks across 9 sections:

- **Printing** (11): deterministic `tyToString` / `termToString`.
- **tyEq** (8): structural type equality.
- **termEq** (9): alpha-equivalence, binder scoping, type annotations.
- **freeVars** (9): sorted, de-duplicated extraction with binder scoping.
- **Typing — Engine A** (14): `infer`/`check` on I, K, S, pairs, sums, case.
- **principalType** (20): bidirectional `infer` and Algorithm-W inference
  agree on a closed corpus, with rigid type variables in `inferWRigid` and
  flexible, renamed ones in `inferW`.
- **Ill-typed rejection** (8): `App(TT,TT)`, `Fst(TT)`, domain mismatch, free
  variables, mismatched case branches.
- **Normalization** (23): small-step and NbE agree on beta, projections, case,
  an `S K K` reduction and open terms; divergent terms raise `Diverge`.
- **Curry-Howard bridge** (21): `typeToProp` mappings, `termToProof` produces
  closed proofs with no open assumptions, `proves` for I/K/S/pair combinators,
  `BridgeScope` on sums, `Type` on ill-typed terms, and cross-checks against
  `Proof.isTheorem` and `Logic.isTautology`.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
