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

   Further down: a term order and utilities, positions and rewrite traces,
   bounded joinability, four rewriting strategies and an indexed innermost
   normaliser, critical pairs with positions and confluence checks, the
   Knuth-Bendix order, a completion procedure that reports why it stopped,
   and a parser and printer with infix operators.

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

  (* `toString` renders f(a,b), a constant or a variable as its bare name,
     and a binary symbol still in prefix form.  A variable and a constant of
     the same name print alike: the text does not say which names are
     variables, so the parsers below (`parseTerm` and the rest) take the list
     of variable names as an argument.  `toStringInfix` prints declared
     operators between their arguments. *)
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

  (* do the two terms have the same normal form under `normalize`?  For a
     confluent terminating system this is joinability.  For other systems it
     can say false of two terms that do rewrite to a common term, because
     `normalize` follows one strategy (see `joinableWithin`), and it raises
     `Loop` when `normalize` does. *)
  val joinable : rules -> term -> term -> bool

  (* lexicographic path order.  `lpoGt prec s t` holds iff `s >_lpo t`, where
     `prec (f, g)` means symbol `f` is strictly greater than `g` in the
     precedence.  Argument lists are compared left-to-right (lexicographic
     status).  `prec` must be a strict partial order (irreflexive and
     transitive) for the result to be a reduction order; with anything else
     rules oriented by it need not terminate. *)
  val lpoGt : (string * string -> bool) -> term -> term -> bool

  (* build a precedence predicate from a list of symbols, highest first. *)
  val precedenceOf : string list -> (string * string -> bool)

  (* the non-trivial critical pairs from overlapping the second rule into
     the first: for every non-variable position of the first rule's left side
     whose subterm unifies with the second rule's left side, the pair
     (first rule applied at the root, second rule applied at that position).
     One direction only: `criticalPairs r2 r1` gives the overlaps of r1 into
     r2, and a whole system needs both (`allCriticalPairs` does that).  The
     rules are renamed apart first, and the results keep those names: the
     variables of the first rule carry the prefix @1_, those of the second
     @2_.  `criticalPairsAt` also gives the positions. *)
  val criticalPairs : rule -> rule -> (term * term) list

  (* Knuth-Bendix completion.  `complete prec maxSteps eqs` orients the
     equations with the LPO induced by `prec`, computes and joins critical
     pairs, and interreduces, returning SOME of a confluent terminating
     rewrite system, or NONE if some equation cannot be oriented or the step
     cap is exceeded.  One step processes one equation.  A single
     normalisation that needs more steps than `normalize` allows also gives
     NONE; `Loop` is not raised. *)
  val complete : (string * string -> bool) -> int -> (term * term) list -> rules option

  (* ================================================================
     Additions.  Everything above is unchanged; everything below is new.
     ================================================================ *)

  (* ---- terms ---- *)

  (* a total order on terms: every variable is below every application;
     variables compare by name; applications by symbol, then by their
     argument lists left to right (a proper prefix is smaller).
     `compare (a, b) = EQUAL` exactly when `termEq a b`. *)
  val compare  : term * term -> order

  (* every subterm in pre-order (the term itself first), repeats included;
     `subterms t` is `subtermAt t` mapped over `positions t`. *)
  val subterms : term -> term list

  (* the function symbols of a term, sorted and unique (as `vars` does for
     variables).  A symbol used at two arities is listed once. *)
  val symbols  : term -> string list

  (* every (symbol, arity) pair used in the terms, sorted and unique.  A
     symbol used at two arities appears twice; `match` and `unify` treat such
     uses as different symbols, so this is how to find them. *)
  val arities    : term list -> (string * int) list
  (* does every application in the term use a listed (symbol, arity) pair? *)
  val wellFormed : (string * int) list -> term -> bool

  (* `toString` of both sides around " -> ". *)
  val ruleToString : rule -> string

  (* a proper rewrite rule: the left side is not a variable and every
     variable of the right side occurs in the left side.  The rewriting
     functions accept any pair; a variable left side matches everywhere.
     They leave a variable that only the right side has as it stands; the
     critical-pair and confluence functions below read such a rule as
     rewriting to every instance, any term in the place of that variable. *)
  val isRule        : rule -> bool
  val isLeftLinear  : rules -> bool      (* no variable twice in a left side *)
  val isCollapsing  : rule -> bool       (* right side is a variable *)
  val isDuplicating : rule -> bool       (* a variable more often right than left *)
  val isErasing     : rule -> bool       (* a left variable missing on the right *)
  val isGroundRule  : rule -> bool       (* no variables at all *)

  (* ---- substitutions ---- *)

  (* `apply (compose s2 s1) t = apply s2 (apply s1 t)`; in a substitution
     that binds a variable twice the first binding counts, as in `apply`. *)
  val compose  : subst -> subst -> subst
  val domain   : subst -> string list            (* bound variables, sorted, unique *)
  (* keep the bindings of the listed variables, order unchanged *)
  val restrict : string list -> subst -> subst

  (* `isInstance s t`: is `s` an instance of `t` (does `t` match `s`)? *)
  val isInstance : term -> term -> bool
  (* equal up to a renaming of variables (each is an instance of the other) *)
  val isVariant  : term -> term -> bool
  (* `ruleSubsumes r1 r2`: is r2 an instance of r1, both sides under one
     substitution? *)
  val ruleSubsumes : rule -> rule -> bool

  (* `renameApart avoid t` renames exactly the variables of `t` that are in
     `avoid`; each gets the first of x_1, x_2, ... (x its old name) that is
     not in `avoid`, not a variable of `t` and not already handed out.  Other
     variables keep their names, and distinct variables stay distinct. *)
  val renameApart : string list -> term -> term

  (* least general generalisation (anti-unification, Plotkin 1970): the most
     specific term of which both arguments are instances.  Where the two
     terms differ the result has a variable g1, g2, ... (numbered left to
     right, skipping names that occur in either argument); the same pair of
     differing subterms always gets the same variable.  Where both have the
     same variable it is kept. *)
  val lgg : term -> term -> term

  (* a most general simultaneous unifier of all the pairs, or NONE.  The
     same algorithm and the same result form as `unify`, and the same cost:
     every new binding is applied to the whole substitution so far, so the
     time is at least quadratic in the number of bindings and in the depth of
     two long chains, and the unifier itself can be exponentially larger than
     the terms. *)
  val unifyAll : (term * term) list -> subst option

  (* ---- positions ---- *)

  (* a position is the list of argument indices on the way down from the
     root, counted from 0; [] is the root.  So [1, 0] in f(a, g(b)) is b. *)
  type pos = int list

  (* every position in pre-order (root first, then left to right), variable
     positions included.  The total length of the result is the sum of the
     depths of all nodes. *)
  val positions : term -> pos list
  (* NONE when the position does not exist in the term (also for a negative
     index); the same for the next two. *)
  val subtermAt : term -> pos -> term option
  val replaceAt : term -> pos -> term -> term option
  (* apply one rule at one position; NONE if the position does not exist or
     the left side does not match there. *)
  val rewriteAt : rule -> pos -> term -> term option

  (* every redex as (position, index of the rule in the list, from 0), in
     pre-order and by rule index within a position.  The first entry, if any,
     is the step `rewrite1` takes. *)
  val redexes : rules -> term -> (pos * int) list
  (* every one-step reduct, one per entry of `redexes` and in that order
     (so the same term can appear more than once). *)
  val reducts : rules -> term -> term list

  (* the derivation `normalizeBounded` follows, one entry per step: where the
     rule was applied, which rule, and the term after the step.  The last
     term is the normal form; [] means the term was already normal.  NONE
     under the same condition as `normalizeBounded`. *)
  val normalizeTrace : int -> rules -> term -> (pos * int * term) list option

  (* `joinableWithin n rs a b`: is there a term reachable from `a` in at most
     `n` steps and from `b` in at most `n` steps, any rule at any position?
     This is joinability proper (bounded), where `joinable` only compares the
     two normal forms that `normalize` happens to reach: the two agree for a
     confluent terminating system, but for [a -> b, a -> c] `joinable` calls
     a and c not joinable, although a rewrites to c.  The search keeps every
     term reached, which can be exponential in `n`.  n <= 0 is `termEq`. *)
  val joinableWithin : int -> rules -> term -> term -> bool

  (* ---- strategies ---- *)

  datatype strategy =
      LeftmostOutermost      (* what `rewrite1` does *)
    | LeftmostInnermost      (* the leftmost redex with no redex below it *)
    | ParallelOutermost      (* every redex with no redex above it, at once *)
    | ParallelInnermost      (* every redex with no redex below it, at once *)

  (* one step; the first rule in the list that applies at a chosen position
     is used.  NONE if the term is in normal form. *)
  val rewrite1With  : strategy -> rules -> term -> term option
  (* normalise with a step cap, which behaves as in `normalizeBounded`; a
     parallel step counts as one step. *)
  val normalizeWith : strategy -> int -> rules -> term -> term option

  (* a rule set prepared for repeated use: rules are grouped by the root
     symbol and arity of their left sides, so a node is only matched against
     the rules that could apply there. *)
  type index
  val compile    : rules -> index
  val indexRules : index -> rules
  (* the same result as `normalizeBounded cap (indexRules ix)` *)
  val normalizeIndexed   : int -> index -> term -> term option
  (* the same result as `normalizeWith LeftmostInnermost cap (indexRules ix)`,
     by an evaluator that normalises each argument once and, after a step,
     only looks at the instantiated right side again. *)
  val normalizeInnermost : int -> index -> term -> term option

  (* ---- critical pairs and confluence ---- *)

  (* the overlaps behind `criticalPairs r1 r2`, with where they come from:
     `pos` is a non-variable position of the left side of r1 whose subterm
     unifies with the left side of r2, `peak` is the instantiated left side
     of r1, `left` is the peak rewritten by r1 at the root and `right` the
     peak rewritten by r2 at `pos`.  Pairs with equal sides are included
     (`criticalPairs` drops them), except the root overlap of a rule with a
     variant of itself when it is trivial.  Dropping the pairs with equal
     sides gives exactly `criticalPairs r1 r2`, in the same order.  Variables
     carry the prefixes @1_ (from r1) and @2_ (from r2). *)
  val criticalPairsAt : rule -> rule
                        -> {pos : pos, peak : term, left : term, right : term} list

  (* the non-trivial critical pairs of a whole system: every rule into every
     rule, itself included, each overlap once.  Each pair has its variables
     renamed to x, y, z, u, v, w, x6, x7, ... in order of appearance, and
     pairs equal up to renaming or up to swapping the sides are listed once.
     A rule overlaps itself at the root too; that pair is trivial for a
     proper rule (`isRule`), but f(x) -> y gives x = y. *)
  val allCriticalPairs : rules -> (term * term) list

  (* the critical pairs whose sides have different normal forms, each
     normalised (leftmost-innermost) with the given step cap; NONE if a
     normalisation needs more steps.  For a terminating system the list is
     empty exactly when the system is locally confluent, hence confluent.  A
     listed pair of a non-confluent system may still be joinable some other
     way; `joinableWithin` searches for that. *)
  val unjoinableCriticalPairs : int -> rules -> (term * term) list option
  (* `SOME true` when the list above is empty: always right, also for rules
     that are not proper, read as said at `isRule`.  `SOME false` is right
     for a terminating system.  NONE as above.  The cap bounds the steps, not
     the size of the terms, which can double with every step. *)
  val isLocallyConfluent : int -> rules -> bool option

  (* left-linear with no overlap at all (trivial ones count as overlaps) *)
  val isOrthogonal : rules -> bool
  (* every overlap is at the root of the left side *)
  val isOverlay    : rules -> bool
  (* every rule has `lpoGt prec lhs rhs`: the system terminates *)
  val terminatesByLpo : (string * string -> bool) -> rules -> bool

  (* ---- Knuth-Bendix order ---- *)

  (* Knuth-Bendix order as in Baader and Nipkow, "Term Rewriting and All
     That", definition 5.4.18.  A variable weighs `varWeight`, an application
     `weight f` plus its arguments.  `kboGt k s t` holds iff no variable
     occurs more often in t than in s and either s is heavier, or the weights
     are equal and one of: t is a variable and s is f(f(...f(t))) for one
     unary f; the root of s is above the root of t in `prec`; or the roots
     are the same symbol with the same number of arguments and the first
     arguments that differ are in the order.  It is a reduction order when
     the weights are admissible (`kboAdmissible`) and `prec` is a strict
     order.  Weights are summed without overflow. *)
  val kboGt : {weight : string -> int, varWeight : int,
               prec : string * string -> bool} -> term -> term -> bool

  (* admissibility over a signature given as (symbol, arity) pairs (see
     `arities`): varWeight > 0, no negative weight, every constant weighs at
     least varWeight, and a unary symbol of weight 0 is above every other
     listed symbol in `prec`.  A name at two arities is two symbols, and
     `prec` cannot put one above the other, so a unary symbol of weight 0
     whose name is also listed at another arity is not admissible. *)
  val kboAdmissible : {weight : string -> int, varWeight : int,
                       prec : string * string -> bool}
                      -> (string * int) list -> bool

  (* ---- completion that reports ---- *)

  datatype outcome =
      Completed    of rules
    | Unorientable of rules * (term * term) list
    | StepLimit    of rules * (term * term) list
    | SizeLimit    of rules * (term * term) list

  (* what completion did, in order *)
  datatype inference =
      Delete   of term * term          (* an equation whose sides normalise alike *)
    | Orient   of (term * term) * rule (* a normalised equation and the rule made of it *)
    | Postpone of term * term          (* a normalised equation neither way round *)
    | Collapse of rule * rule          (* a rule turned back into an equation because
                                          the second (new) rule rewrites its left side *)
    | Simplify of rule * rule          (* a rule before and after its right side was
                                          normalised *)
    | Deduce   of term * term          (* a new equation from a critical pair *)

  (* Knuth-Bendix completion with any reduction order (`lpoGt prec`, `kboGt
     k`, ...): `order s t` must mean s > t.  Differences from `complete`:
     - an equation that cannot be oriented is set aside and tried again after
       every new rule; only when nothing else is left is the result
       `Unorientable (rules so far, the equations left)`;
     - `maxSteps` bounds the equations processed (as in `complete`) and
       `maxRewrite` the steps of each single normalisation; running into
       either gives `StepLimit (rules so far, equations not yet processed)`;
     - `maxSize` bounds the nodes of each single term: completion stops with
       `SizeLimit (rules so far, equations not yet processed)` rather than
       make a larger one, be it a side of a critical pair or a term on the
       way to a normal form, even if it would shrink again later.  An input
       equation with a larger side also ends this way when its turn comes;
     - in these three results the rules and the equations together still
       present the input theory, so a run can be taken up again from them
       with higher limits;
     - equations equal up to renaming or swapping are kept once, every rule
       and equation is renamed to x, y, z, ... when it is made, and each
       overlap is computed once;
     - the smallest equation is taken first, ties in `compare` order.
     `Completed rs` is a confluent, terminating, interreduced system for the
     input equations, rules in the order they were made.  No exception
     escapes unless `order` raises one.

     Cost.  The step limits alone do not bound time or memory in practice:
     terms can grow exponentially with the number of steps, and do so on some
     sets of three small equations.  `maxSize` is what stops that.  With all
     three limits the work is polynomial in them, but the bound is a high one:
     a step normalises every critical pair of the new rule with every rule so
     far, up to maxSize overlaps for each rule and direction, with up to
     maxRewrite steps for each side, and every pair that does not join is kept
     as an equation of up to 2 * maxSize nodes.  The time `order` takes comes
     on top (it is called at most twice per step).  Choose maxSize
     somewhat above the largest term expected, not as large as possible. *)
  val completeWith : {order : term -> term -> bool, maxSteps : int,
                      maxRewrite : int, maxSize : int}
                     -> (term * term) list -> outcome
  val completeTrace : {order : term -> term -> bool, maxSteps : int,
                       maxRewrite : int, maxSize : int}
                      -> (term * term) list -> outcome * inference list

  (* ---- reading and writing terms ---- *)

  (* The text syntax.  A name is a run of letters, digits, _ ' @ or a run of
     the characters !#$%&*+-/:<=>?\^|~. (so `+`, `0`, `x'`, `<=` are names);
     the runs `->` and `=` are reserved.  A name followed by `(` is an
     application, `f(a,b)` or `c()`; otherwise it is a variable if it is in
     the declared variable list and a constant if not.  Between two operands
     a declared infix operator may stand: higher `prec` binds tighter, LEFT
     and RIGHT give the grouping of operators of equal `prec`.  Parentheses
     group.  Spaces, tabs and line ends separate tokens.  ASCII only. *)
  datatype assoc = LEFT | RIGHT
  type infixOp = {sym : string, prec : int, assoc : assoc}
  type syntax  = {vars : string list, infixes : infixOp list}

  (* `offset` is the index in the input of the first character that cannot
     be used: the start of the first name or character that does not fit what
     comes before it, or the input's length at an unexpected end. *)
  datatype 'a parsed =
      Parsed of 'a
    | ParseError of {offset : int, message : string}

  val parseTermWith     : syntax -> string -> term parsed
  val parseRuleWith     : syntax -> string -> rule parsed            (* l -> r *)
  val parseEquationWith : syntax -> string -> (term * term) parsed   (* l = r *)
  (* rules separated by `;` or by line ends outside parentheses; empty
     entries are skipped *)
  val parseRulesWith    : syntax -> string -> rules parsed

  (* the same with no infix operators; the first argument is the variable
     list; NONE on any error.  `parseTerm (vars t) (toString t) = SOME t`
     whenever the names in `t` are names of this syntax and no constant of
     `t` has the name of one of its variables. *)
  val parseTerm     : string list -> string -> term option
  val parseRule     : string list -> string -> rule option
  val parseEquation : string list -> string -> (term * term) option
  val parseRules    : string list -> string -> rules option

  (* like `toString`, but a two-argument application of a declared infix
     operator is written `a op b`, with parentheses only where the parser
     needs them (also where LEFT and RIGHT operators have the same `prec`);
     `parseTermWith {vars = vars t, infixes = ops}` reads the
     result back as `t` under the condition given for `parseTerm`. *)
  val toStringInfix : infixOp list -> term -> string
end
