module

public import StressTensor.Affine.Locality.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! If the marked cell lies in the outer half of the observation
window, every active patch in the inner quarter admits a complete
band around the patch. No band around the marked cell is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D : Finset Site} {a b : Setting D}
    {s k : ℕ} {α d H B K N C l L : ℝ} {o y : Site} {v u : Velocity}
    {R : Action ν D μ s α d l H N C}

def Interior (R : Action ν D μ s α d l H N C) (a : Setting D) (v : Velocity) (L : ℝ) : Prop :=
  ∀ w : Velocity, (∀ i, (latticeRadius i:ℝ) ≤ L/4 → w i = 0) →
    (∀ i, v i = 0 → w i = 0) → R.run a w = 0

private theorem place (i j : Site) :
    (latticeRadius i:ℝ) ≤ (latticeRadius (i-j):ℝ) + latticeRadius j := by
  have h := radius_triangle i j 0
  rw [sub_zero, sub_zero] at h
  exact_mod_cast h

theorem boundary_band (hd : Window D 0 L) (hy : L/2 ≤ (latticeRadius y:ℝ))
    (hs : 128*(s:ℝ) ≤ L) (hk : 64*(k:ℝ) ≤ L)
    (ho : (latticeRadius o:ℝ) ≤ L/4 + s)
    (ha : Valid ν s α d a) :
    Band o o k (D.filter fun i => latticeRadius (i-y) ≤ 3*s) ∧ Full ν s α D a.b o k := by
  refine ⟨Or.inl ⟨by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; omega, ?_⟩, ?_⟩
  · intro i hi
    have hi' : (latticeRadius (y-i):ℝ) ≤ 3*s := by
      rw [radius_symm]
      exact_mod_cast (Finset.mem_filter.mp hi).2
    have ht : 8*(k:ℝ) ≤ latticeRadius (i-o) := by
      linarith only [hi', place y i, place i o, hy, hs, hk, ho, Nat.cast_nonneg (α := ℝ) s]
    exact_mod_cast ht
  intro i hi
  have hi' : (latticeRadius (i-o):ℝ) ≤ 8*k := by exact_mod_cast hi
  have hD := hd.inside i (by
    rw [sub_zero]
    linarith only [place i o, hi', ho, hs, hk, Nat.cast_nonneg (α := ℝ) s])
  exact ⟨hD, ha.lower i hD⟩

theorem boundary_cost (hs : 0 < s) (hl : l ≤ 1) (hC : 0 < C) (hN : 0 ≤ N)
    (hL : (s:ℝ) ≤ L) (hd : Window D 0 L) (hy : L/2 ≤ (latticeRadius y:ℝ))
    (ha : Valid ν s α d a) (hb : Allowed ν s d b) (ht : Change a b y s) (hlink : R.link a b)
    (h₁ : Interior R a v L) (h₂ : Interior R b v L)
    (ho : (latticeRadius (o-y):ℝ) ≤ 33*L) (hu : Small o s l H u)
    (hz : ∀ i, v i = 0 → u i = 0) :
    L2Bound μ (R.run b u - R.run a u) (factor C N * weight s y o L ^ (-N)) := by
  have hs' := Nat.cast_pos (α := ℝ) |>.mpr hs
  have hpos := weight_pos s y o (hs'.trans_le hL).le
  have hweight : weight s y o L * s ≤ 35*L := by
    rw [weight, add_mul, add_mul, div_mul_cancel₀ _ hs'.ne', div_mul_cancel₀ _ hs'.ne']
    linarith
  rcases le_or_gt (latticeRadius o:ℝ) (L/4 + s) with hot | hot
  · rcases lt_or_ge L (128*(s:ℝ)) with hsmall | hlarge
    · have hg : weight s y o L ≤ 50000 * 1 :=
        le_of_mul_le_mul_right (by linarith) hs'
      have hh := pay hC.le hN hpos hg
      rw [Real.one_rpow, mul_one] at hh
      exact ((R.single b hb o u hu).sub (R.single a ha.allowed o u hu)).mono
        ((show C+C ≤ 4*C by linarith).trans hh)
    let k := ⌊L/64⌋₊
    have h₀ : 64*(k:ℝ) ≤ L := by
      have := Nat.floor_le (show 0 ≤ L/64 by linarith)
      unfold k
      linarith
    have h₁' : 2*s ≤ k := Nat.le_floor (by push_cast; linarith)
    have h₂' : L ≤ 128*(k:ℝ) := by
      have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have ht : L/64 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    obtain ⟨hband,hfull⟩ := boundary_band hd hy hlarge h₀ hot ha
    have hbound := R.paired a b ha.allowed hb hlink _ _ _ _ h₁' ht.match_center hband hfull u hu
    have hg : weight s y o L ≤ 50000 * ((k:ℝ)/s) := by
      rw [← mul_div_assoc, le_div_iff₀ hs']
      linarith
    refine hbound.mono (le_trans ?_ (pay hC.le hN hpos hg))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hinner (i) (hi : (latticeRadius i:ℝ) ≤ L/4) : u i = 0 := by
    apply hu.zero
    have hio := place o i
    rw [radius_symm] at hio
    linarith [mul_le_of_le_one_left hs'.le hl]
  rw [h₁ u hinner hz, h₂ u hinner hz, sub_zero]
  exact (L2Bound.zero μ).mono (mul_nonneg (factor_pos hC _).le (Real.rpow_nonneg hpos.le _))

theorem boundary {R : Action ν D μ s α d l (H*B) (N+7) C}
    (hs : 0 < s) (hl : l ≤ 1) (hK : 0 < K) (hC : 0 < C) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hp : PartitionAt s l H K) (hL : (s:ℝ) ≤ L) (hd : Window D 0 L)
    (hy : L/2 ≤ (latticeRadius y:ℝ)) (hy' : (latticeRadius y:ℝ) ≤ 16*L)
    (ha : Valid ν s α d a) (hb : Allowed ν s d b) (ht : Change a b y s)
    (hlink : R.link a b) (h₁ : Interior R a v L) (h₂ : Interior R b v L)
    (hv : Moderate y s B v) :
    L2Bound μ (R.run b v - R.run a v) (total K (factor C (N+7)) * (L/s)^(-N)) := by
  have hD (i) (hi : i ∈ D) : (latticeRadius (i-y):ℝ) ≤ 32*L := by
    have hh := hd.outer i hi
    have hiy := radius_triangle i 0 y
    rw [radius_symm 0 y, sub_zero, sub_zero] at hiy
    rw [sub_zero] at hh
    have hiy' : (latticeRadius (i-y):ℝ) ≤ (latticeRadius i:ℝ) + latticeRadius y := by exact_mod_cast hiy
    linarith
  have hpos := (Nat.cast_pos.mpr hs).trans_le hL
  have hc := collect hs hK.le (factor_pos hC (N+7)).le hpos.le hN hp hL hD hB hv
    (R.run b - R.run a) (fun w hw => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, R.congr b w v (fun i hi _ => hw i hi),
        R.congr a w v (fun i hi _ => hw i hi)])
    (fun _ ho _ hu hz => boundary_cost hs hl hC (by positivity) hL hd hy ha hb ht hlink h₁ h₂ ho hu hz)
  exact hc.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr hN)) (sum_pos hK hC N).le)

end StressTensor.Affine.Locality
end
