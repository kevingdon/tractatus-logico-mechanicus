# Tractatus Logico-Mechanicus

> "It's a joke, right?" ... &lt;silence>

*Whereof one cannot speak, thereof one must provide a counterexample.*

A Lean 4 companion to Wittgenstein’s *Tractatus Logico-Philosophicus*.
The joke is optional. The proofs have to compile.

**18 modules · 59 named theorems · 88 passage links**

Can we discard a way of reasoning while keeping what we learned? Start with
[the worked example](Mechanicus/Comparisons.lean) and [the ladder](Mechanicus/Ladder.lean).
A second question runs through the project. When two presentations agree on
all the facts we can express, which further distinctions can we justify?

## Run

With elan, the pinned Lean 4.35.0 toolchain and Python 3.10 or later, run
these commands from this directory. The first command runs the entire audit.
The other two give the short path to interactive exploration.

```sh
python3 verify.py
lake build
lake env lean Examples.lean
```

There are no external Lake packages. The first use of elan may download Lean.
The verification script runs a clean build, examples, axiom reports
and a kernel replay of the project modules against their imports. The audit
uses one replay worker to control peak memory. It accepts the standard Lean
dependencies propext, Quot.sound and Classical.choice. The console report lists the
actual dependencies of each theorem. The module imports are in [Mechanicus.lean](Mechanicus.lean).

## An experiment with the ladder

Let the known premise be p. The two live valuations are (p=true,q=false)
and (p=true,q=true). Start with two questions, whether p ∧ p holds and
whether q holds. A proof uses p as a temporary lemma twice. After erasing
the lemma we still have a proof. After cleaning the agenda only q remains.
Both worlds are still present, and q still distinguishes them. The first
output in Examples.lean is [TLM.Sign.atom false]. Here false is the *name*
of q. The next output is [] because the second experiment keeps only one world.

[TLM.Ladder.throw_away_the_ladder](Mechanicus/Ladder.lean) generalizes this.
Given a derivation with cuts and a list of worlds satisfying its premises,
the theorem establishes four things.

1. The conclusion has a cut-free derivation. The function erase produces it.
2. The conclusion cannot survive the filter as an open question.
3. Any two listed worlds agree on all remaining answers exactly when they
   agreed on every original answer.
4. Running the filter twice gives the same list as running it once.

The two mechanisms are independent. Proof substitution removes cuts.
Question filtering inspects valuations and works even for questions
outside the proof calculus. Soundness connects the two. The calculus has
assumptions, conjunction introduction and projections, plus optional cut.
There is no negation rule. Negated signs do have truth conditions.
Conservativity holds for this calculus. The filter deletes settled questions
of either polarity and can keep redundant open questions. On an empty list
it deletes everything. The theorem establishes neither proof compression nor
a psychological change in a reader. An unanswered question about a matter
outside the language is also different from a question with a constant answer.

## What survives translation?

| Where to look | Result | Limit of the reading |
|---|---|---|
| [Core](Mechanicus/Core.lean) | A predicate factors through an observation map exactly when constant on each fiber. | The resulting predicate on observations need not have a name in a given language. |
| [Showing](Mechanicus/Showing.lean) | Adding a tautology can introduce a new symbol without changing truth conditions. Validity does descend to sense. | Occurrence illustrates one kind of showing. It cannot settle the full issue of logical form. |
| [Infinite](Mechanicus/Infinite.lean) and [Silence](Mechanicus/Silence.lean) | Every two different valuations can be distinguished. No finite formula says all countably many atoms hold. | Silence is a rule for certifying proposed answers. It does not decide definability algorithmically. |
| [Comparisons](Mechanicus/Comparisons.lean) | On the same worlds, countable conjunction makes the forbidden answer possible. | Language choice determines the result. |
| [Syntax](Mechanicus/Syntax.lean) | An occurs check excludes direct self-application in finite simple types. | Recursive types, quotation and Wittgenstein's criticism of Russell need separate treatment. |
| [Attitudes](Mechanicus/Attitudes.lean) | Belief across accessible valuations respects equivalent signs. Literal assent to a sign can violate substitution. | These are two readings. The parser excludes malformed judgements by design. |
| [FormSeries](Mechanicus/FormSeries.lean) | A generated series is least among closed predicates. For the identity operation every predicate containing the seed solves the unfolding equation. | This is a concrete source of slack. No order-theoretic energy is assumed. |
| [Arithmetic](Mechanicus/Arithmetic.lean) | Two terms normalize to the same numeral iff they act identically for every iterated endofunction. Successor on Nat witnesses the converse. | Zero, successor, addition and multiplication only. |
| [Perspective](Mechanicus/Perspective.lean) | Bisimulation exactly captures trace equality for deterministic streams. A hidden toggle cannot be reconstructed from a constant trace. | Observation through traces is a hypothesis. The metaphysical subject is an analogy. |
| [Science](Mechanicus/Science.lean) | A finite record admits opposite next bits. A fixed deterministic transition and initial state imply uniqueness. | No model selection or causal inference procedure is assumed. |
| [Value](Mechanicus/Value.lean) | Two positive linear weightings agree on dominance yet disagree on a tradeoff with identical outcome facts. | This establishes underdetermination relative to an outcome vocabulary. Ethical value need not be a numerical ordering. |
| [Life](Mechanicus/Life.lean) | A half-open history omits its endpoint and admits a longer matching prefix. | The boundary convention is explicit. |
| [Mystical](Mechanicus/Mystical.lean) | Two identical actual points can have distinct possibility horizons. Adding a modal operator distinguishes them. | Existence of a point is presupposed in pointed evaluation. |

## The identity experiment, §§5.526–5.535

[Identity](Mechanicus/Identity.lean) gives a translation for a first-order
fragment with one arbitrary binary relation, equality, conjunction, negation
and nested existential quantification. The source context I is a type of
names. A binder extends it to Option I. A renaming σ can map several names
to one target slot. A target assignment ρ must give distinct slots distinct
objects. The source assignment is ρ ∘ σ.

* An equality compiles to a constant Boolean test on slots.
* An existential either reuses a current slot or binds an object distinct
  from every current slot. The target has no object-language equality atom.
* The semantic price is explicit freshness. The old-slot branch is a family
  indexed by slots. Starting from Empty yields only finite contexts, even
  over an infinite domain. A genuinely infinite free context can give an
  infinitary target. This is a typed translation, not a printed N-only formula.

[Renaming](Mechanicus/Renaming.lean) discharges the distinctness condition for
closed sentences, tests the two-witness formula, proves isomorphism invariance
and constructs a pair of Boolean relations that agree on all closed sentences
while disagreeing at a named pair. This defeats literal labelled recovery.
Recovery up to isomorphism is a separate question. Infinite distinct names
cannot fit in a finite list. Also, a single finite formula over a fixed binary
relation cannot detect surjectivity of an arbitrary Nat-indexed assignment
onto Nat. Quantification over objects is still available in that proof.

## Reading the index

[Index.tsv](Index.tsv) covers all 526 upstream identifiers. Import TLP as
**text** to preserve decimal numbering. The 88 links are interpretive crosswalks,
often many to one. They include 62 out, 10 basis, all 9 deferred entries,
and 7 overlaps with upstream stages 1–4b. The other 438 rows say “No separate
treatment”. A linked passage can motivate a counterexample or a design choice.
Do not add 88 to the upstream proof count. In particular 5.534's claim about
nonsense is much stronger than eliminating an equality symbol.

This is a standalone companion. It does not change or import the upstream
project. Its Boolean valuations align with the upstream Reality type at
universe zero. Here Sign.sense is a predicate on valuations. To compare
consequence in a restricted logical space, restrict the quantifiers to its
possible valuations first. The infinite-support counterexample needs a rich
enough space for the two witness valuations.

The first four columns adapt the classification of [ckitidle, pinned
revision](https://github.com/ckitidle/lean-tractatus-logico-philosophicus/blob/f8f2c049fdf1edeeaf818995669c5c4bff92dda6/analysis/reading/classification.tsv),
© 2026 ckitidle, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Columns were selected and renamed, then supplemented with independent English
annotations. See [upstream notice](UPSTREAM-LICENSE.md). The Lean development
here is independent. For the primary text see the [Wittgenstein Project](https://www.wittgensteinproject.org/w/index.php/Tractatus_Logico-Philosophicus_(static_tree-like_view)).

## Open problems

A reverse translation for arbitrary finite target families, a syntax-level
N-only output pass, a mechanization of Weiss's form-series reconstruction,
and a direct checked bridge to the upstream Mathlib types remain open here.
The ladder theorem models a possible use of elucidation. It cannot establish
the author's intention or certify that the book itself is dispensable.

## Build on it

See [CONTRIBUTING.md](CONTRIBUTING.md) for three small research problems.
Alternative interpretations and countermodels are welcome. The initial
development was generated with OpenAI Codex in a conversation about
Wittgenstein, induction and the difference between saying and showing.
Lean checks the derivations. The philosophical readings are open to criticism.

## License

The original code and documentation are available under the [MIT License](LICENSE).
The adapted [index](Index.tsv) retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
with attribution above. The [upstream notice](UPSTREAM-LICENSE.md) describes the original project.
