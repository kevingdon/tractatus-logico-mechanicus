import Mechanicus.Showing
namespace TLM.Attitudes
open Sign
variable {A : Type}
def Believes (accessible : (A → Bool) → Prop) (p : Sign A) :=
  ∀ w, accessible w → sense p w
theorem transparent (r : (A → Bool) → Prop) : Factors sense (Believes r) :=
  ⟨fun s => ∀ w, r w → s w, fun _ => Iff.rfl⟩

/-- A record of assent to one inscription can distinguish double negation. -/
theorem opaque_record (a : A) : ¬ Factors sense (fun p => p = atom a) := by
  intro h
  have e : sense (atom a) = sense (neg (neg (atom a))) := by
    funext w
    simp [sense]
  have bad := ((descent _ _).mp h _ _ e).mp rfl
  cases bad

inductive Raw (A : Type) where
  | name (a : A)
  | combine (p q : Raw A)
  | gap
def parse : Raw A → Option (Sign A)
  | .name a => some (.atom a)
  | .gap => none
  | .combine p q => do return Sign.conj (← parse p) (← parse q)
def judges (r : (A → Bool) → Prop) (u : Raw A) :=
  ∃ p, parse u = some p ∧ Believes r p
theorem malformed (r : (A → Bool) → Prop) (u v : Raw A) (h : parse u = none) :
    ¬ judges r (.combine v u) := by
  simp [judges,parse,h]
end TLM.Attitudes
