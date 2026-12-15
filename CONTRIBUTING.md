# Contributing

A competing reading is a welcome contribution. If two readings conflict, try
to exhibit the smallest model where they disagree.

## Three starting points

* **§4.1211** — Add a semantic notion of dependence on an atom. Prove that
  dependence implies syntactic occurrence. Use the idle tautology in
  [Showing](Mechanicus/Showing.lean) to refute the converse.
* **§5.53** — Define a finite presentation of the old-name disjunction in
  [Identity](Mechanicus/Identity.lean). Show equivalence to the indexed
  version for a finite context, including the empty context.
* **§6.54** — Define a size measure on proof trees and construct a family
  where substituting a shared lemma increases proof size. Compare the tree
  with a representation that preserves sharing.

## Submitting a change

1. Identify the proposition, the reading you propose and the assumptions it
   requires. Distinguish a choice of definition from a derived result.
2. Keep the Lean files in the TLM namespace. Add new modules under
   Mechanicus and import each directly in Mechanicus.lean. Use a plain
   top-level theorem declaration with its name on the same line so the
   current audit can discover it. Use named namespace blocks and matching ends.
3. Add a small example or counterexample. Update Index.tsv when appropriate.
   Preserve the upstream columns and treat identifiers as strings. For
   additional readings of a mapped passage, link them from the primary module.
4. Run `python3 verify.py` from a clean checkout. The script uses only the
   Python standard library. Keep the Lean toolchain pin and CI checksum in
   sync if proposing an upgrade.
5. Describe what the proof establishes and one thing it leaves open in your PR.
   Mention any use of generated code and how you checked it.

Open an issue for proposed interpretations, translation differences, proof
gaps or counterexamples. A Lean implementation is optional for discussion.
