import Mechanicus.Core
namespace TLM
inductive Sign (A : Type) where
  | atom (a : A)
  | neg (p : Sign A)
  | conj (p q : Sign A)
deriving DecidableEq, Repr

namespace Sign
variable {A : Type}
def sense : Sign A → (A → Bool) → Prop
  | atom a, w => w a = true
  | neg p, w => ¬ sense p w
  | conj p q, w => sense p w ∧ sense q w

def occurs (a : A) : Sign A → Prop
  | atom b => a = b
  | neg p => occurs a p
  | conj p q => occurs a p ∨ occurs a q

def taut (a : A) := neg (conj (atom a) (neg (atom a)))
theorem taut_valid (a : A) (w : A → Bool) : sense (taut a) w :=
  fun h => h.2 h.1

/-- 4.1211 proxy. Adding an idle occurrence preserves sense. -/
theorem occurrence_not_semantic {a b : A} (h : a ≠ b) :
    ¬ Factors sense (occurs a) := by
  intro hf
  have eq : sense (conj (atom b) (taut a)) = sense (atom b) :=
    funext fun w => propext ⟨And.left, fun p => ⟨p, taut_valid a w⟩⟩
  exact h (((descent _ _).mp hf _ _ eq).mp (.inr (.inl rfl)))

/-- A contrasting property of a sign that DOES descend to sense. -/
theorem validity_semantic : Factors (@sense A) (fun p => ∀ w, sense p w) :=
  ⟨fun s => ∀ w, s w, fun _ => Iff.rfl⟩

def Entails (p q : Sign A) := ∀ w, sense p w → sense q w
theorem mutual_entailment (p q : Sign A) :
    Entails p q ∧ Entails q p ↔ sense p = sense q := by
  constructor
  · exact fun ⟨h,k⟩ => funext fun w => propext ⟨h w,k w⟩
  · intro e
    unfold Entails
    rw [e]
    exact ⟨fun _ => id, fun _ => id⟩
end Sign
end TLM
