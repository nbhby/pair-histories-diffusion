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

section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace ATGR15

def bit (m i : Nat) : Nat := if m.testBit i then 1 else 0

def countExcept (j m : Nat) : Nat :=
  ((List.range 5).map (fun i => if i = j then 0 else bit m i)).sum

/-- Integer collision weight in units of 1/24. -/
def weight (j m : Nat) : Nat :=
  if countExcept j m = 2 then 1 + bit m j
  else if countExcept j m = 4 then 3 else 0

def total (j : Nat) : Nat :=
  ((List.range 32).map (weight j)).sum

def single (j i a : Nat) : Nat :=
  ((List.range 32).map (fun m => if bit m i = a then weight j m else 0)).sum

def pair (j i k a b : Nat) : Nat :=
  ((List.range 32).map (fun m =>
    if bit m i = a ∧ bit m k = b then weight j m else 0)).sum

def oddCore (m : Nat) : Bool :=
  (((List.range 4).map (bit m)).sum % 2 == 1)

def parityMass (j : Nat) : Nat :=
  ((List.range 32).map (fun m => if oddCore m then weight j m else 0)).sum

theorem normalization : total 4 = 24 ∧ total 3 = 24 := by decide
theorem noEmpty : weight 4 0 = 0 ∧ weight 3 0 = 0 := by decide
theorem sameSingles : ∀ i : Fin 5, ∀ a : Fin 2, single 4 i a = single 3 i a := by decide
theorem samePairs : ∀ i k : Fin 5, ∀ a b : Fin 2,
    pair 4 i k a b = pair 3 i k a b := by decide
theorem differentParity : parityMass 4 = 0 ∧ parityMass 3 = 12 := by decide
end ATGR15
end

section
/-! Uniformization including inactive events. x is the real displacement,
d the current direction, a the active fraction, p the conditional step
probability. The recursion evaluates the true squared displacement. -/
namespace Rack
open Filter Topology

noncomputable def moment (a p : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0,x,_ => x^2
  | n+1,x,d => a*(p*moment a p n (x+d) (-d) + (1-p)*moment a p n x (-d)) +
      (1-a)*moment a p n x d

theorem discrete (a p : ℝ) (n : ℕ) (x d : ℝ) (hd : d^2=1) :
    moment a p n x d = x^2 + n*a*p*(1-p) +
      (p*x*d+p^2/2)*(1-(1-2*a)^n) := by
  induction n generalizing x d with
  | zero => simp [moment]
  | succ n ih =>
    have hn : (-d)^2=1 := by simpa using hd
    rw [moment,ih _ _ hn,ih _ _ hn,ih _ _ hd,pow_succ,Nat.cast_succ]
    linear_combination (a*p - a*p^2*(1-(1-2*a)^n)) * hd

noncomputable def weight (b : ℝ) (n : ℕ) :=
  Real.exp (-b) * (b^n/(n.factorial:ℝ))

lemma geometric (b r : ℝ) :
    HasSum (fun n : ℕ => weight b n * r^n) (Real.exp (b*(r-1))) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (b*r)).mul_left (Real.exp (-b))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -b+b*r=b*(r-1) by ring] at hs
  refine hs.congr_fun ?_
  intro n
  rw [weight,mul_pow]
  ring

theorem unit (b : ℝ) : HasSum (weight b) 1 := by simpa using geometric b 1

theorem count (b : ℝ) : HasSum (fun n : ℕ => weight b n * n) b := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  have hh := (unit b).mul_left b
  rw [mul_one] at hh
  apply hh.congr_fun
  intro n
  rw [weight,weight,Nat.factorial_succ,pow_succ]
  push_cast
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp

noncomputable def msd (ν a p t d : ℝ) :=
  ∑' n : ℕ, weight (ν*t) n * moment a p n 0 d

theorem finite_time (ν a p t d : ℝ) (hd : d^2=1) :
    msd ν a p t d = ν*t*a*p*(1-p) + p^2/2*(1-Real.exp (-(2*ν*a*t))) := by
  have hh := ((count (ν*t)).mul_right (a*p*(1-p))).add
    (((unit (ν*t)).sub (geometric (ν*t) (1-2*a))).mul_left (p^2/2))
  rw [show ν*t*(1-2*a-1) = -(2*ν*a*t) by ring,
      show ν*t*(a*p*(1-p)) = ν*t*a*p*(1-p) by ring] at hh
  unfold msd
  refine (hh.congr_fun ?_).tsum_eq
  intro n
  rw [discrete _ _ _ _ _ hd]
  ring

theorem slope {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (p d : ℝ) (hd : d^2=1) :
    Tendsto (fun t => msd ν a p t d / (2*t)) atTop (𝓝 (ν*a*p*(1-p)/2)) := by
  have he : Tendsto (fun t => Real.exp (-(2*ν*a*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*ν*a)))
  have ht : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hh := (tendsto_const_nhds (x:=ν*a*p*(1-p)/2)).add
    (((tendsto_const_nhds (x:=1)).sub he).const_mul (p^2/2) |>.div_atTop ht)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [finite_time _ _ _ _ _ hd]
  field_simp

theorem diffusivity {k g l : ℝ} (hk : 0 < k) (hg : 0 < g) (hl : 0 ≤ l)
    (d : ℝ) (hd : d^2=1) :
    Tendsto (fun t => msd (k+g) ((k+l)/(k+g)) (k/(k+l)) t d / (2*t))
      atTop (𝓝 (k*l/(2*(k+l)))) := by
  have h := slope (ν:=k+g) (a:=(k+l)/(k+g)) (by positivity) (by positivity) (k/(k+l)) d hd
  convert h using 2
  field_simp
  ring

end Rack
end

section
/-! There are 32 candidate collision masks, including the zero-weight empty mask. The thermal clock is not thinned.
Labels are zero-based, with the first four wired to the rack. -/
open Filter Topology ATGR15
noncomputable section
namespace Rack

def base (j : ℕ) (f : ℕ → ℝ) :=
  ((List.range 32).map (fun m => (ATGR15.weight j m : ℝ)*f m)).sum / 24

def expect (e : ℝ) (f : ℕ → ℝ) := (1-e)*base 4 f + e*base 3 f

lemma mask_sum (l : List ℕ) (w : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (x y : ℝ) :
    (l.map (fun m => (w m : ℝ)*(if P m then x else y))).sum =
      ((l.map (fun m => if P m then w m else 0)).sum:ℝ)*(x-y) + (l.map w).sum*y := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add]
    by_cases h : P m <;> simp [h] <;> ring

theorem pairs (e : ℝ) (i k : Fin 5) (a b : Fin 2) :
    let f := fun m => if bit m i = a ∧ bit m k = b then (1:ℝ) else 0
    expect e f = expect (1-e) f := by
  dsimp only [expect,base]
  rw [mask_sum,mask_sum]
  change (1-e)*(((pair 4 i k a b:ℝ)*(1-0)+(total 4:ℝ)*0)/24) +
    e*(((pair 3 i k a b:ℝ)*(1-0)+(total 3:ℝ)*0)/24) = _
  change _ = (1-(1-e))*(((pair 4 i k a b:ℝ)*(1-0)+(total 4:ℝ)*0)/24) +
    (1-e)*(((pair 3 i k a b:ℝ)*(1-0)+(total 3:ℝ)*0)/24)
  rw [samePairs i k a b]
  ring

def eventLaw (e : ℝ) (i k : Fin 5) (z : Fin 2 × Fin 2) :=
  expect e (fun m => if bit m i = z.1 ∧ bit m k = z.2 then (1:ℝ) else 0)

theorem pair_records (e : ℝ) (i k : Fin 5) (l : List (Fin 2 × Fin 2)) :
    (l.map (eventLaw e i k)).prod = (l.map (eventLaw (1-e) i k)).prod := by
  have hh : eventLaw e i k = eventLaw (1-e) i k := by
    funext z
    exact pairs e i k z.1 z.2
  rw [hh]

theorem switch (e x y : ℝ) :
    expect e (fun m => if oddCore m then x else y) = (e/2)*x+(1-e/2)*y := by
  unfold expect base
  rw [mask_sum,mask_sum]
  change (1-e)*(((parityMass 4:ℝ)*(x-y)+(total 4:ℝ)*y)/24) +
    e*(((parityMass 3:ℝ)*(x-y)+(total 3:ℝ)*y)/24) = _
  rw [normalization.1,normalization.2,differentParity.1,differentParity.2]
  push_cast
  ring

def raw (k g e : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun x _ => x^2)
    (fun _ prev x d => (k*prev (x+d) (-d) + g*expect e (fun m =>
       if oddCore m then prev x (-d) else prev x d))/(k+g))

lemma raw_succ (k g e : ℝ) (n : ℕ) (x d : ℝ) :
    raw k g e (n+1) x d = (k*raw k g e n (x+d) (-d) + g*expect e (fun m =>
      if oddCore m then raw k g e n x (-d) else raw k g e n x d))/(k+g) := rfl

theorem reduction {k g e : ℝ} (hk : 0 < k) (hg : 0 < g) (he : 0 ≤ e)
    (n : ℕ) (x d : ℝ) :
    raw k g e n x d = moment ((k+g*e/2)/(k+g)) (k/(k+g*e/2)) n x d := by
  induction n generalizing x d with
  | zero => rfl
  | succ n ih =>
    rw [raw_succ,switch,ih,ih,ih,moment]
    have hp : 0 < k+g*e/2 := by positivity
    field_simp
    ring

def rate (k g e : ℝ) := k*(g*e/2)/(2*(k+g*e/2))

def physical (k g e t d : ℝ) :=
  ∑' n : ℕ, Rack.weight ((k+g)*t) n * raw k g e n 0 d

theorem actual {k g e : ℝ} (hk : 0 < k) (hg : 0 < g) (he : 0 ≤ e)
    {d : ℝ} (hd : d^2=1) :
    Tendsto (fun t => physical k g e t d / (2*t)) atTop (𝓝 (rate k g e)) := by
  simp only [physical,reduction hk hg he]
  exact diffusivity (l:=g*e/2) hk hg (by positivity) d hd

theorem separation {k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    Tendsto (fun e => rate k g e / e) (𝓝[>] (0:ℝ)) (𝓝 (g/4)) ∧
    Tendsto (fun e => rate k g (1-e)) (𝓝[>] (0:ℝ)) (𝓝 (k*g/(4*k+2*g))) := by
  have hc : ContinuousAt (fun e => k*g/(4*(k+g*e/2))) 0 := by
    fun_prop (disch := norm_num; positivity)
  have ht : ContinuousAt (fun e => rate k g (1-e)) 0 := by
    unfold rate
    fun_prop (disch := norm_num; positivity)
  constructor
  · have hh := hc.continuousWithinAt (s:=Set.Ioi 0)
    unfold ContinuousWithinAt at hh
    dsimp only at hh
    rw [show k*g/(4*(k+g*0/2))=g/4 by field_simp; ring] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have hp : 0 < e := he
    unfold rate
    field_simp
    norm_num
  · have hh := ht.continuousWithinAt (s:=Set.Ioi 0)
    unfold ContinuousWithinAt at hh
    dsimp only at hh
    rwa [show rate k g (1-0) = k*g/(4*k+2*g) by
      unfold rate
      rw [sub_zero]
      field_simp
      ring] at hh
end Rack
end
end

section
namespace Rack
open ATGR15
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def swap45 (m : Fin 32) : Fin 32 :=
  ⟨(m.val%8 + 16*bit m 3 + 8*bit m 4)%32, Nat.mod_lt _ (by decide)⟩

theorem permutes : ∀ m : Fin 32, swap45 (swap45 m) = m ∧
    ATGR15.weight 4 (swap45 m) = ATGR15.weight 3 m ∧
    ATGR15.weight 3 (swap45 m) = ATGR15.weight 4 m := by decide

def swap : Fin 32 ≃ Fin 32 where
  toFun := swap45
  invFun := swap45
  left_inv m := (permutes m).1
  right_inv m := (permutes m).1

def mass (e : ℝ) (m : Fin 32) :=
  ((1-e)*(ATGR15.weight 4 m:ℝ) + e*(ATGR15.weight 3 m:ℝ))/24

theorem matched_histogram (e : ℝ) (F : ℝ → ℝ) :
    ∑ m, F (mass e m) = ∑ m, F (mass (1-e) m) := by
  apply Fintype.sum_equiv swap
  intro m
  congr 1
  unfold mass
  change _ = ((1-(1-e))*(ATGR15.weight 4 (swap45 m):ℝ) +
    (1-e)*(ATGR15.weight 3 (swap45 m):ℝ))/24
  rw [(permutes m).2.1,(permutes m).2.2]
  ring

theorem positive_mass {e : ℝ} (he : 0 < e) (hu : e < 1) (m : Fin 32) :
    0 < mass e m ↔ 0 < ATGR15.weight 4 m ∨ 0 < ATGR15.weight 3 m := by
  have hp : 0 < 1-e := sub_pos.mpr hu
  unfold mass
  constructor
  · intro h
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn.1,Nat.eq_zero_of_le_zero hn.2] at h
    norm_num at h
  · rintro (h|h) <;> positivity

theorem same_support {e : ℝ} (he : 0 < e) (hu : e < 1) (m : Fin 32) :
    0 < mass e m ↔ 0 < mass (1-e) m := by
  rw [positive_mass he hu,positive_mass (by linarith : 0 < 1-e) (by linarith)]

def dir (s m : ℕ) := ((s%2 == 1) ^^ oddCore m)

theorem gear_update : ∀ i m : Fin 32, ∀ s : Fin 2,
    dir s (i.val ^^^ m.val) = (dir s i ^^ oddCore m) ∧
    dir (1-s.val) i = !(dir s i) ∧
    (i.val ^^^ m.val) ^^^ m.val = i.val := by decide

end
end Rack
end
