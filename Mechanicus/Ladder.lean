import Mechanicus.Showing
import Mechanicus.Elucidation
/-! A small proof calculus. Proofs live in Type so erasure builds actual trees.
The flag enables temporary lemmas. The base system has no cut constructor. -/
namespace TLM.Ladder
open Sign
variable {A : Type}
abbrev Context (A : Type) := Sign A → Prop
def add (Γ : Context A) (p : Sign A) : Context A := fun q => q = p ∨ Γ q

inductive Tree : Bool → Context A → Sign A → Type where
  | hyp {b Γ p} (h : Γ p) : Tree b Γ p
  | pair {b Γ p q} : Tree b Γ p → Tree b Γ q → Tree b Γ (.conj p q)
  | left {b Γ p q} : Tree b Γ (.conj p q) → Tree b Γ p
  | right {b Γ p q} : Tree b Γ (.conj p q) → Tree b Γ q
  | cut {Γ p q} : Tree true Γ p → Tree true (add Γ p) q → Tree true Γ q

variable {Γ Δ : Context A} {p q : Sign A} {b : Bool}

variable [DecidableEq A]
def eraseWith {b : Bool} {Γ : Context A} {p : Sign A} (d : Tree b Γ p) (env : ∀ r, Γ r → Tree false Δ r) :
    Tree false Δ p :=
  match d with
  | .hyp h => env _ h
  | .pair u v => .pair (eraseWith u env) (eraseWith v env)
  | .left u => .left (eraseWith u env)
  | .right u => .right (eraseWith u env)
  | .cut (p:=s) u v =>
    let lemmaTree := eraseWith u env
    eraseWith v (fun r h =>
      if e : r = s then e.symm ▸ lemmaTree else env r (Or.resolve_left h e))

def erase (d : Tree b Γ p) : Tree false Γ p :=
  eraseWith d (fun _ h => .hyp h)

def liftTree {p : Sign A} : Tree false Γ p → Tree true Γ p
  | .hyp h => .hyp h
  | .pair u v => .pair (liftTree u) (liftTree v)
  | .left u => .left (liftTree u)
  | .right u => .right (liftTree u)

omit [DecidableEq A] in
theorem sound (d : Tree b Γ p) (w : A → Bool)
    (h : ∀ r, Γ r → sense r w) : sense p w := by
  induction d with
  | hyp m => exact h _ m
  | pair _ _ u v => exact ⟨u h,v h⟩
  | left _ u => exact (u h).1
  | right _ u => exact (u h).2
  | cut _ _ u v =>
    apply v
    rintro r (rfl|m)
    · exact u h
    · exact h _ m

theorem conservative : Nonempty (Tree true Γ p) ↔ Nonempty (Tree false Γ p) :=
  ⟨fun ⟨d⟩ => ⟨erase d⟩,fun ⟨d⟩ => ⟨liftTree d⟩⟩

def answer : Sign A → (A → Bool) → Bool
  | .atom a, w => w a
  | .neg r, w => !(answer r w)
  | .conj r s, w => answer r w && answer s w

omit [DecidableEq A] in
theorem correct (r : Sign A) (w : A → Bool) : answer r w = true ↔ sense r w := by
  induction r with
  | atom => exact Iff.rfl
  | neg r ih => simp [answer,sense,← ih]
  | conj r s u v => simp [answer,sense,u,v]

open Agenda
/-- Removing a provable question requires no update of the possibilities.
The same theorem returns an actual base derivation packaged in Nonempty. -/
theorem throw_away_the_ladder (d : Tree true Γ p)
    (ws : List (A → Bool)) (qs : List (Sign A))
    (models : ∀ w ∈ ws, ∀ r, Γ r → sense r w) :
    Nonempty (Tree false Γ p) ∧
    p ∉ clean answer ws qs ∧
    (∀ x ∈ ws, ∀ y ∈ ws, agree answer (clean answer ws qs) x y ↔ agree answer qs x y) ∧
    clean answer ws (clean answer ws qs) = clean answer ws qs := by
  refine ⟨⟨erase d⟩,?_,fun _ hx _ hy => preserves _ _ _ hx hy,idempotent _ _ _⟩
  intro m
  obtain ⟨y,hy,hn⟩ := ((witnesses _ _ _).mp (List.mem_filter.mp m).2).2
  have ht := (correct p y).mpr (sound (erase d) y (models y hy))
  simp [ht] at hn

/-- A real cut followed by two uses of the derived lemma. -/
def exampleProof : Tree true (fun r : Sign Bool => r = .conj (.atom true) (.atom false))
    (.conj (.atom true) (.atom true)) :=
  .cut (p:=.atom true)
    (.left (q:=.atom false) (.hyp rfl))
    (.pair (.hyp (.inl rfl)) (.hyp (.inl rfl)))
end TLM.Ladder
