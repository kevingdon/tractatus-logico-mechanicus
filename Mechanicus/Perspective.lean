import Mechanicus.Core
namespace TLM.View
structure System (X O : Type) where
  see : X → O
  next : X → X
variable {X Y O E : Type}
def trace (s : System X O) (x : X) : Nat → O
  | 0 => s.see x
  | n+1 => trace s (s.next x) n

def Bisim (s : System X O) (t : System Y O) (R : X → Y → Prop) :=
  ∀ x y, R x y → s.see x = t.see y ∧ R (s.next x) (t.next y)

theorem coinduction (s : System X O) (t : System Y O) (R : X → Y → Prop)
    (h : Bisim s t R) {x y} (r : R x y) : trace s x = trace t y := by
  funext n
  induction n generalizing x y with
  | zero => exact (h x y r).1
  | succ _ ih => exact ih (h x y r).2

theorem complete (s : System X O) (t : System Y O) :
    Bisim s t (fun x y => trace s x = trace t y) := by
  intro x y h
  exact ⟨congrFun h 0, funext fun n => congrFun h (n+1)⟩

def stream (O : Type) : System (Nat → O) O :=
  ⟨fun f => f 0, fun f i => f (i+1)⟩

/-- Collapse a hidden-state model to its manifestation. -/
theorem presentation (s : System X O) :
    Bisim s (stream O) (fun x y => trace s x = y) := by
  rintro x _ rfl
  exact ⟨rfl,rfl⟩

theorem coincidence (s : System X O) (x : X) (L : Lang (Nat → O) E) :
    Same L (trace s x) (trace (stream O) (trace s x)) := by
  intro e
  rw [← coinduction _ _ _ (presentation s) (x:=x) rfl]

def hidden : System Bool Bool := ⟨fun _ => true, Bool.not⟩
theorem no_subject (L : Lang (Nat → Bool) E) :
    ¬ Definable (pull (trace hidden) L) (fun x => x = true) := by
  have e : trace hidden true = trace hidden false :=
    coinduction hidden hidden (fun _ _ => True) (fun _ _ _ => ⟨rfl,trivial⟩) trivial
  exact obstruction (fiber_same _ _ e) rfl (by decide)
end TLM.View
