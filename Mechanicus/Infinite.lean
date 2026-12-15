import Mechanicus.Showing
namespace TLM
open Sign
/-- Finite support, even when the space of atoms is infinite. -/
def bound : Sign Nat → Nat
  | atom n => n+1
  | neg p => bound p
  | conj p q => max (bound p) (bound q)

theorem locality (p : Sign Nat) (v w : Nat → Bool)
    (h : ∀ i, i < bound p → v i = w i) : sense p v ↔ sense p w := by
  induction p with
  | atom i => simp only [sense,h i (Nat.lt_succ_self i)]
  | neg p ih => exact not_congr (ih h)
  | conj p q ih jh =>
    exact and_congr (ih fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
      (jh fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))

def finiteLang : Lang (Nat → Bool) (Sign Nat) := ⟨sense⟩
theorem separates {v w} (h : Same finiteLang v w) : v = w := by
  funext i
  have e : v i = true ↔ w i = true := h (.atom i)
  cases a : v i <;> cases b : w i <;> simp_all

def allOn (v : Nat → Bool) := ∀ i, v i = true
/-- Pairwise separation is weaker than definability of every invariant. -/
theorem no_finite_universal : ¬ Definable finiteLang allOn := by
  rintro ⟨p,h⟩
  let w := fun i => decide (i < bound p)
  have t := (h (fun _ => true)).mpr (fun _ => rfl)
  have u := (locality p (fun _ => true) w (by intro i hi; simp [w,hi])).mp t
  have f := (h w).mp u (bound p)
  simp [w] at f

/-- A controlled extension by one countable conjunction. -/
def omegaLang : Lang (Nat → Bool) (Nat → Sign Nat) :=
  ⟨fun ps w => ∀ n, sense (ps n) w⟩
theorem countable_universal : Definable omegaLang allOn :=
  ⟨atom, fun _ => Iff.rfl⟩
end TLM
