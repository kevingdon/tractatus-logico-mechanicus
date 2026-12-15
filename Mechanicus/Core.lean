import Std
/-! Semantics is relative to a language. Nothing requires all predicates to be definable. -/
namespace TLM
structure Lang (W E : Type) where
  holds : E → W → Prop

variable {W E X : Type}
def Definable (L : Lang W E) (P : W → Prop) :=
  ∃ e, ∀ w, L.holds e w ↔ P w
def Same (L : Lang W E) (x y : W) :=
  ∀ e, L.holds e x ↔ L.holds e y
def Factors (f : W → X) (P : W → Prop) :=
  ∃ Q : X → Prop, ∀ w, Q (f w) ↔ P w

theorem obstruction {L : Lang W E} {P : W → Prop} {x y : W}
    (h : Same L x y) (a : P x) (b : ¬ P y) : ¬ Definable L P := by
  rintro ⟨e, he⟩
  exact b ((he y).mp ((h e).mp ((he x).mpr a)))

/-- The precise extra condition for a predicate to descend to observations.
No selection of representatives or surjectivity assumption is required. -/
theorem descent (f : W → X) (P : W → Prop) :
    Factors f P ↔ ∀ x y, f x = f y → (P x ↔ P y) := by
  constructor
  · rintro ⟨Q,h⟩ x y e
    rw [← h x, ← h y, e]
  · intro h
    refine ⟨fun z => ∃ w, f w = z ∧ P w, fun w => ?_⟩
    exact ⟨fun ⟨v,e,p⟩ => (h v w e).mp p, fun p => ⟨w,rfl,p⟩⟩

def pull (f : W → X) (L : Lang X E) : Lang W E :=
  ⟨fun e w => L.holds e (f w)⟩

theorem fiber_same (f : W → X) (L : Lang X E) {x y : W}
    (h : f x = f y) : Same (pull f L) x y := by
  intro e
  change L.holds e (f x) ↔ L.holds e (f y)
  rw [h]
end TLM
