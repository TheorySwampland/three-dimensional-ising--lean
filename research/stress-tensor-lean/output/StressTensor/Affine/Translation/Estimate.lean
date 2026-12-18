module

public import StressTensor.Affine.Translation.Separated

/-! The separated-test power estimate on the actual Ising lattice.
The partition depends on the geometry, never on the test functions.
The conditional spin moment is taken on D, without the derivative halo. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)

theorem exists_product_power (ν : CriticalState) {d : ℝ} (hd : 0 < d) (L : ℕ) :
    ∃ η κ C K R₀ : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧ 0 < K ∧ 0 < R₀ ∧
    ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ (s:ℝ)^η →
      ∀ (D : Finset Site) (o : Site) (b : Site → ℝ) (S : Finset ↥D) (e : Fin 3),
        Geometry ν d L s M D o b S e →
          ∃ (ι : Type) (_de : DecidableEq ι) (π : ↥D → ι) (bad : Finset ↥D),
            Resolution s M b S π bad ∧
            ∀ f : Space D → ℝ, Measurable f → MemLp (lowReading π b S f) 8 (law ν D) →
            let N := lpNorm (lowReading π b S f) 8 (law ν D)
            let X := spinPair ν b S (translation s e) π f
            size ν X ≤ C * (s:ℝ)^(-κ) * N ∧
            (∀ G : SpinConfiguration → ℝ, Integrable G ν.val.toMeasure →
              |∫ σ, G σ * X σ ∂ν.val.toMeasure| ≤ C * (s:ℝ)^(-κ) * N *
                lpNorm (conditional ν D (fun σ => |G σ|)) 8 ν.val.toMeasure) ∧
            (∀ R : ℝ, R₀ ≤ R → D ⊆ outerBox R → ∀ T : Finset Site, Outside R T →
              ∀ G : SpinConfiguration → ℝ, SpinLocal T G →
                |∫ σ, X σ * G σ ∂ν.val.toMeasure| ≤
                  K * (C * (s:ℝ)^(-κ)) * N * size ν G) := by
  obtain ⟨η,κ,C,hη,hκ,hC,h⟩ := exists_fourth_power ν hd L
  obtain ⟨K,hK,hk⟩ := exists_exterior ν
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp hk
  refine ⟨η,κ,C,K,max 1 R₀,hη,hκ,hC,hK,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [h] with s hs
  intro M hm hM D o b S e hd'
  obtain ⟨ι,de,π,bad,hr,hi⟩ := hs M hm hM D o b S e hd'
  refine ⟨ι,de,π,bad,hr,?_⟩
  intro f hm' hf
  have hc : 0 ≤ C * (s:ℝ)^(-κ) := by positivity
  refine ⟨hi.absolute hc hm' hf,fun _ => hi.weight hc hm' hf,?_⟩
  intro R he hu T ht G hg
  exact hi.separated hc hm' hf hK.le (hR R ((le_max_right _ _).trans he)) hu ht hg

end StressTensor.Affine.Translation
end

