(* rewrite.sig

   First-order term rewriting in pure Standard ML: terms, substitution,
   (one-way) matching, Robinson unification with occurs-check, leftmost-
   outermost rewriting and normalisation, the lexicographic path order (LPO),
   critical-pair computation, and Knuth-Bendix completion.

   A term is a variable or a function symbol applied to a (possibly empty)
   list of argument terms:

       datatype term = Var of string | App of string * term list

   Constants are nullary applications, e.g. `App ("e", [])`.  A substitution is
   an association list from variable names to terms; `apply` performs the
   (simultaneous) substitution.

   Dependency-free.  No FFI, threads, clock or randomness: every operation is
   deterministic and produces identical results under MLton and Poly/ML.
   Variable renaming for critical pairs uses a fixed, deterministic primed
   scheme, so critical pairs and completed systems are reproducible. *)

signature REWRITE =
sig
  datatype term = Var of string | App of string * term list

  type subst = (string * term) list
  type rule  = term * term            (* lhs -> rhs *)
  type rules = rule list

  (* concrete syntax: variables are lower-case-initial identifiers unless they
     appear in the supplied variable set; here `toString` renders f(a,b),
     constants as bare names, and a binary symbol is still shown prefix. *)
  val toString : term -> string

  val termEq   : term -> term -> bool
  val vars     : term -> string list          (* sorted, unique *)
  val size     : term -> int                  (* number of nodes *)
  val isVar    : term -> bool

  (* apply a substitution everywhere (simultaneous, single pass) *)
  val apply    : subst -> term -> term

  (* one-way matching: `match pat t` returns SOME s with `apply s pat = t`
     when `pat` matches `t`, otherwise NONE. *)
  val match    : term -> term -> subst option

  (* Robinson unification with occurs-check.  `unify s t` returns a most
     general unifier as a (resolved) substitution, or NONE if none exists. *)
  val unify    : term -> term -> subst option

  (* one leftmost-outermost rewrite step using the first applicable rule,
     or NONE if the term is in normal form. *)
  val rewrite1 : rules -> term -> term option

  (* normalise to a normal form.  Assumes the system terminates; bounded
     internally to a large step cap and raising `Loop` if exceeded. *)
  exception Loop
  val normalize : rules -> term -> term

  (* normalise with an explicit step cap; NONE if more than that many steps
     are needed.  A cap of 0 or less allows no steps, so it succeeds only on a
     term already in normal form. *)
  val normalizeBounded : int -> rules -> term -> term option

  (* are two terms joinable (equal normal forms) under a rewrite system? *)
  val joinable : rules -> term -> term -> bool

  (* lexicographic path order.  `lpoGt prec s t` holds iff `s >_lpo t`, where
     `prec (f, g)` means symbol `f` is strictly greater than `g` in the
     precedence.  Argument lists are compared left-to-right (lexicographic
     status). *)
  val lpoGt : (string * string -> bool) -> term -> term -> bool

  (* build a precedence predicate from a list of symbols, highest first. *)
  val precedenceOf : string list -> (string * string -> bool)

  (* all non-trivial critical pairs obtained by overlapping the two rules
     (the rules are renamed apart first). *)
  val criticalPairs : rule -> rule -> (term * term) list

  (* Knuth-Bendix completion.  `complete prec maxSteps eqs` orients the
     equations with the LPO induced by `prec`, computes and joins critical
     pairs, and interreduces, returning SOME of a confluent terminating
     rewrite system, or NONE if some equation cannot be oriented or the step
     cap is exceeded.  One step processes one equation.  A single
     normalisation that needs more steps than `normalize` allows also gives
     NONE; `Loop` is not raised. *)
  val complete : (string * string -> bool) -> int -> (term * term) list -> rules option
end
