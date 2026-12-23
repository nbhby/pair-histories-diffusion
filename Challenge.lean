module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Paired histories and diffusion

The five switch indices are zero-based. Weight is counted in units of
1/24. A record is a finite sequence for one fixed pair. The physical
second moment is a Poisson sum of the recursion on actual displacement.
The probability interpretation takes 0 ≤ e ≤ 1. Path-space coupling and
the first moment are arguments in the accompanying note.
-/
namespace ATGR15
/-- Indicator of the i-th binary digit of the collision mask, starting at zero. -/
def bit (m i : Nat) : Nat := if m.testBit i then 1 else 0

/-- Number of set bits among the lowest five except at position j. -/
def countExcept (j m : Nat) : Nat :=
  ((List.range 5).map (fun i => if i = j then 0 else bit m i)).sum

/-- Integer collision weight in units of 1/24. -/
def weight (j m : Nat) : Nat :=
  if countExcept j m = 2 then 1 + bit m j
  else if countExcept j m = 4 then 3 else 0

/-- Total integer weight of all five-bit masks for distinguished index j. -/
def total (j : Nat) : Nat :=
  ((List.range 32).map (weight j)).sum

/-- True exactly when an odd number among the first four switches flips. -/
def oddCore (m : Nat) : Bool :=
  (((List.range 4).map (bit m)).sum % 2 == 1)

/-- The two distinguished-index laws both have total weight 24. -/
theorem normalization : total 4 = 24 ∧ total 3 = 24 := by
  sorry


/-- Neither component law puts mass on the empty flip. -/
theorem noEmpty : weight 4 0 = 0 ∧ weight 3 0 = 0 := by
  sorry

end ATGR15

namespace Rack
/-- Poisson probability of n events with mean b for b nonnegative. -/
noncomputable def weight (b : ℝ) (n : ℕ) :=
  Real.exp (-b) * (b^n/(n.factorial:ℝ))
end Rack

open Filter Topology ATGR15
noncomputable section
namespace Rack

/-- Mean of a mask function under the indicated component law for j equal to 3 or 4. -/
def base (j : ℕ) (f : ℕ → ℝ) :=
  ((List.range 32).map (fun m => (ATGR15.weight j m : ℝ)*f m)).sum / 24

/-- Mixture of the two means, with weight e on the law setting aside zero-based position 3. -/
def expect (e : ℝ) (f : ℕ → ℝ) := (1-e)*base 4 f + e*base 3 f

/-- Single-collision probability of projected mark z for the chosen switch indices, for e between zero and one. -/
def eventLaw (e : ℝ) (i k : Fin 5) (z : Fin 2 × Fin 2) :=
  expect e (fun m => if bit m i = z.1 ∧ bit m k = z.2 then (1:ℝ) else 0)

/-- For each fixed pair the probability products of all finite lists of independent projected marks agree at e and 1-e. -/
theorem pair_records (e : ℝ) (i k : Fin 5) (l : List (Fin 2 × Fin 2)) :
    (l.map (eventLaw e i k)).prod = (l.map (eventLaw (1-e) i k)).prod := by
  sorry

/-- Recursively averaged squared displacement after n more events from displacement x and direction d. Particle events have rate k and switch events rate g. -/
def raw (k g e : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun x _ => x^2)
    (fun _ prev x d => (k*prev (x+d) (-d) + g*expect e (fun m =>
       if oddCore m then prev x (-d) else prev x d))/(k+g))

/-- Diffusion coefficient from the uncentered second moment in the physical parameter range. -/
def rate (k g e : ℝ) := k*(g*e/2)/(2*(k+g*e/2))

/-- Poisson mixture at time t of the event-count second moments starting at displacement zero with direction d. -/
def physical (k g e t d : ℝ) :=
  ∑' n : ℕ, Rack.weight ((k+g)*t) n * raw k g e n 0 d

/-- At positive clock rates and d squared equal to one the Poisson mixture divided by 2t converges to the stated rate. -/
theorem actual {k g e : ℝ} (hk : 0 < k) (hg : 0 < g) (he : 0 ≤ e)
    {d : ℝ} (hd : d^2=1) :
    Tendsto (fun t => physical k g e t d / (2*t)) atTop (𝓝 (rate k g e)) := by
  sorry


/-- The rate at e is asymptotically linear and the reflected rate tends to a positive constant as e decreases to zero. -/
theorem separation {k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    Tendsto (fun e => rate k g e / e) (𝓝[>] (0:ℝ)) (𝓝 (g/4)) ∧
    Tendsto (fun e => rate k g (1-e)) (𝓝[>] (0:ℝ)) (𝓝 (k*g/(4*k+2*g))) := by
  sorry

/-- Probability of a particular five-bit mask at mixture weight e in the unit interval. -/
def mass (e : ℝ) (m : Fin 32) :=
  ((1-e)*(ATGR15.weight 4 m:ℝ) + e*(ATGR15.weight 3 m:ℝ))/24

/-- Every real-valued test summed over mask masses agrees for e and 1-e. -/
theorem matched_histogram (e : ℝ) (F : ℝ → ℝ) :
    ∑ m, F (mass e m) = ∑ m, F (mass (1-e) m) := by
  sorry


/-- For interior mixture weights the same masks have positive mass. -/
theorem same_support {e : ℝ} (he : 0 < e) (hu : e < 1) (m : Fin 32) :
    0 < mass e m ↔ 0 < mass (1-e) m := by
  sorry

/-- Direction bit given by the exclusive or of position parity and the parity of the four wired switches. -/
def dir (s m : ℕ) := ((s%2 == 1) ^^ oddCore m)

/-- Mask parity updates the direction, a particle step reverses it and repeating a mask restores the switches. -/
theorem gear_update : ∀ i m : Fin 32, ∀ s : Fin 2,
    dir s (i.val ^^^ m.val) = (dir s i ^^ oddCore m) ∧
    dir (1-s.val) i = !(dir s i) ∧
    (i.val ^^^ m.val) ^^^ m.val = i.val := by
  sorry

end Rack
end
