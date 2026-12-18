module

public import StressTensor.Ward.Remainder.Recovery
public import StressTensor.Ward.Remainder.Local
public import StressTensor.Ward.Quadratic.Support
import StressTensor.Affine.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Full windows have the usual even or inversion-odd mixing gain.
A window cut by the boundary is disjoint from the velocity support,
so its local coefficient vanishes exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open StressTensor.Affine (domain strength label origin)
open Affine.Exchange (pairing Gain)
open Contact (physicalBox)

variable {ν : CriticalState} {D : Finset Site} {s n k b m : ℕ} {a B e K p M R : ℝ}
    {o : Site} {U : Variation} {V : ℝ → Site → Variation}

def reach (b s : ℕ) (M : ℝ) := b * ⌊(s:ℝ) * M⌋₊

theorem window_size (hs : 0 < s) (hM : 1 ≤ M) : s ≤ ⌊(s:ℝ)*M⌋₊ :=
  Nat.le_floor (le_mul_of_one_le_right (by positivity) hM)

theorem reach_gt (hs : 0 < s) (hM : 1 ≤ M) (hb : 2 ≤ b) :
    ⌊(s:ℝ)*M⌋₊ < reach b s M := by
  have h := hs.trans_le (window_size hs hM)
  unfold reach
  exact lt_mul_of_one_lt_left h hb

theorem reach_le (hM : 0 < M) (b s : ℕ) : (reach b s M:ℝ) ≤ b * (s*M) := by
  rw [reach,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)

private theorem radius_comparison {r : ℕ} {t : ℝ}
    (hnp : 0 < n) (hn : r ≤ n) (hk : n ≤ k) (he : 0 < e) (het : e ≤ t) :
    ((r:ℝ)/k)^t ≤ ((n:ℝ)/k)^e := by
  apply (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hn) (by positivity : (0:ℝ) ≤ k)) (he.le.trans het)).trans
  have hkp := hnp.trans_le hk
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (by positivity)) het

theorem remote_full (g : Gain ν b K p) (hs : Odd s) (hM : 1 ≤ M) (he : 0 < e)
    (hp : e ≤ p ∨ (InversionOdd o U ∧ e ≤ p+1))
    (h : Masks ν (translate o (domain s M)) s U B) :
    Remote ν o (reach b s M) (spinCell ν (translate o (domain s M)) s o U) e (K*(B+B)) := by
  intro k hk T ht G hg
  let F := spinCell ν (translate o (domain s M)) s o U
  let r := ⌊(s:ℝ)*M⌋₊
  have hr := hs.pos.trans_le (window_size hs.pos hM)
  have hu := (reach_gt hs.pos hM g.factor).le
  have hf : SpinLocal (translate o (domain s M)) F := Affine.cell_local _ _ _ _ _ _ _
  have hh : ∃ t : ℝ, e ≤ t ∧ |pairing ν F G| ≤ K * ((r:ℝ)/k)^t *
      UniqueCFT.Report.Response.size ν F * UniqueCFT.Report.Response.size ν G := by
    rcases hp with hp|⟨ho,hp⟩
    · exact ⟨p,hp,g.plain o r k hr hk T ht F G hf hg (Affine.cell_flip _ _ _ _ _ _)
        (Affine.cell_mean _ _ _ _ _ _ _)⟩
    exact ⟨p+1,hp,Quadratic.odd_gain ν g hs ho hr hk hg ht⟩
  obtain ⟨t,het,hb⟩ := hh
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (UniqueCFT.Report.Response.size_nonneg _ _))
  rw [mul_right_comm K (B+B)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (radius_comparison (hr.trans_le hu) hu hk he het) g.pos.le)
    (h.cell o) (UniqueCFT.Report.Response.size_nonneg _ _) (mul_nonneg g.pos.le (by positivity))

theorem cell_zero (ν : CriticalState) (s : ℕ) (o : Site)
    (hu : ∀ i ∈ D, U.1 i = 0 ∧ U.2 i = 0) : spinCell ν D s o U = 0 := by
  funext σ
  have hz (w : Noise D) : fluctuation ν D (strength ν s) U.1 U.2
      (label D s o) (origin D s o) σ w = 0 := by
    rw [Affine.fluctuation_congr (v := 0) (δ := 0) ν _ _ _ hu]
    simpa only [zero_smul,zero_mul] using fluctuation_smul ν D (strength ν s) U.1 U.2
      (label D s o) (origin D s o) 0 σ w
  rw [spinCell, ← fluctuation_mean]
  simp [hz]

theorem window_or_zero (ν : CriticalState) (h : Quadratic.Remote R V)
    (hR : 16 ≤ R) (ha : 0 < a) (hM : 1 ≤ M) (s : ℕ) (o : Site)
    (hs : a*(s*M) ≤ 1) :
    window (physicalBox R a) s M o = translate o (domain s M) ∨
      spinCell ν (window (physicalBox R a) s M o) s o (V a o) = 0 := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hi (i : Site) (h : i ∈ translate o (domain s M)) :
      ‖latticePoint a i - latticePoint a o‖ ≤ 1 := by
    rw [← offset,Quadratic.offset_norm ha]
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
      (mem_box_iff_latticeRadius_le.mp (mem_translate.mp h))).trans
      (Nat.floor_le (by positivity))) ha.le
  by_cases ho : ‖latticePoint a o‖ ≤ R/2
  · left
    apply Finset.inter_eq_right.mpr
    intro i h'
    apply Contact.mem_physicalBox ha
    linarith only [hR,ho,hi i h',norm_le_norm_sub_add (latticePoint a i) (latticePoint a o)]
  right
  apply cell_zero
  intro i h'
  apply h a ha o (by linarith) i
  have hi' := hi i (Finset.mem_inter.mp h').2
  rw [norm_sub_rev] at hi'
  linarith only [hR,ho,hi',norm_le_norm_sub_add (latticePoint a o) (latticePoint a i)]

theorem remote_window (g : Gain ν b K p) (hs : Odd s) (hM : 1 ≤ M) (he : 0 < e)
    (hp : e ≤ p ∨ (InversionOdd o (V a o) ∧ e ≤ p+1))
    (hr : Quadratic.Remote R V) (hR : 16 ≤ R) (ha : 0 < a) (hu : a*(s*M) ≤ 1)
    (h : Masks ν (window (physicalBox R a) s M o) s (V a o) B) :
    Remote ν o (reach b s M)
      (spinCell ν (window (physicalBox R a) s M o) s o (V a o)) e (K*(B+B)) := by
  rcases window_or_zero ν hr hR ha hM s o hu with hw|hz
  · rw [hw] at h ⊢
    exact remote_full g hs hM he hp h
  rw [hz]
  intro k _ _ _ G _
  have hb := (h Finset.univ).nonneg
  have hK := g.pos
  have hg := UniqueCFT.Report.Response.size_nonneg ν G
  simp only [pairing, Pi.zero_apply,zero_mul,integral_zero,abs_zero]
  positivity

end StressTensor.Ward.Remainder
end
