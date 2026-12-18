module

public import StressTensor.Affine.Translation.Power
public import StressTensor.Affine.Edge.Mask

/-! Projection and uniform score bounds on the magnetic window box.
The random subset of visible cells is free after the scale and center
are fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTModel.Ising3D
open UniqueCFT.Observation
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

def BoxControl (ν : CriticalState) (s n : ℕ) (κ C : ℝ) (S : Finset ↥(box n)) (e : Fin 3) : Prop :=
  let D := box n
  let b := strength ν s
  let M := (n:ℝ)/s
  L2Bound (Local.reportLaw (prior ν D) (masked D b S))
    (score ν D b (translation s e) 0) (C * M^3) ∧
  ∃ (ι : Type) (_de : DecidableEq ι) (π : ↥D → ι) (bad : Finset ↥D),
    Resolution s (24*M) b S π bad ∧
    TestBound (Amplified.lowSplit π) (prior ν D) (signal D b)
      (direction D b (translation s e) 0) (masked D b S) (C * (s:ℝ)^(-κ))

theorem BoxControl.size {ν : CriticalState} {s n : ℕ} {κ C : ℝ}
    {S : Finset ↥(box n)} {e : Fin 3} (h : BoxControl ν s n κ C S e) :
    size ν (meanScore ν (box n) (strength ν s) (translation s e) 0 S) ≤ C * (s:ℝ)^(-κ) := by
  obtain ⟨_, _, _, _, _, _, hπ⟩ := h
  exact size_of_test_bound hπ

theorem box_power (ν : CriticalState) (hσ : Norm.TranslationBound ν 27) :
    ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, s ≤ n → (n:ℝ)/s ≤ (s:ℝ)^η →
        ∀ (o : Site) (A : Finset (Label (box n) s o)) (e : Fin 3),
          BoxControl ν s n κ C (visible (box n) (label (box n) s o) A) e := by
  obtain ⟨α,κ,C,hα,hκ,hC,hp⟩ := test_power ν (by norm_num : (0:ℝ) < 27) 3 hσ
  obtain ⟨B,hB,hb⟩ := hσ
  let η := min α exponent / 2
  have hη : 0 < η := half_pos (lt_min hα exponent_pos)
  refine ⟨η,κ,max C B,hη,hκ,lt_max_of_lt_left hC,?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 24))
  filter_upwards [hp,hb,Edge.geometry,ht,eventually_ge_atTop 1] with s hP hL hG h₂₄ hs
  intro n hsn hn o A e
  let M := (n:ℝ)/s
  have hs₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hM : 1 ≤ M := (one_le_div hs₀).mpr (by exact_mod_cast hsn)
  have hM₀ := zero_lt_one.trans_le hM
  have hM' : 24*M ≤ (s:ℝ)^(min α exponent) := by
    refine (mul_le_mul h₂₄ hn hM₀.le (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hs₀, show η+η = min α exponent from add_halves _]
  have hM₁ := hM'.trans (Real.rpow_le_rpow_of_exponent_le hs₁ (min_le_left _ _))
  have hM₂ := hM'.trans (Real.rpow_le_rpow_of_exponent_le hs₁ (min_le_right _ _))
  have hx : M*s = n := div_mul_cancel₀ _ hs₀.ne'
  have hr (i : Site) (hi : i ∈ box n) : (latticeRadius (i-0):ℝ) ≤ M*s := by
    rw [sub_zero, hx]
    exact_mod_cast mem_box_iff_latticeRadius_le.mp hi
  have hw := Edge.strength_sq ν hs (le_refl s) (by omega)
  refine ⟨(hL M hM 0 (box n) hr _ hw _ e).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)), ?_⟩
  have h₃ : s ≤ 3*s := by omega
  have hgeo := hG (ν := ν) (d := 27) (by linarith : 1 ≤ 3*M)
    (by linarith : 3*M ≤ (s:ℝ)^exponent) (by omega : s ≤ 2*n+1)
    (by push_cast; rw [mul_assoc, hx]; linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hs.trans hsn]) (Edge.region_box n)
    (o := 0) (fun i hi => (hr i hi).trans
      (mul_le_mul_of_nonneg_right (by linarith : M ≤ 3*M) hs₀.le)) h₃ h₃ h₃
    (Edge.constant_grid (box n) s o _) (Edge.visible_mask A) (by norm_num) hw e
  rw [show 8*(3*M) = 24*M by ring] at hgeo
  obtain ⟨ι,de,π,bad,hres,hπ⟩ := hP _ (by linarith : 1 ≤ 24*M) hM₁ _ 0 _ _ _ hgeo
  exact ⟨ι,de,π,bad,hres,TestBound.mono _ hπ
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

end StressTensor.Affine.Translation
end

