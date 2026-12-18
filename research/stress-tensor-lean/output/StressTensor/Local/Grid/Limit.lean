module

public import StressTensor.Local.Grid.Tensor

/-!
The sampled magnetic moments have a common square-integrable Wick
majorant.  The mask can depend on the mesh, since only its eventual
membership at almost every point enters the separated pointwise limit.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {m : ℕ → Finset Site}
    (h : IsMagneticCFTLimit ν z μ W Δ) (L k : ℕ)

theorem stable_tuple (hm : Stable m) (R : ℝ) :
    ∃ A : Set (Point 2), ∀ᵐ x ∂configurationVolume R k, ∀ᶠ s in atTop,
      (∀ i, (grid s).site (x i) ∈ Box s L ∩ m s) ↔ ∀ i, x i ∈ A := by
  obtain ⟨A,hA⟩ := (stable_box L).inter hm
  have he : ∀ᵐ x ∂configurationVolume R k, ∀ i, ∀ᶠ s in atTop,
      (grid s).site (x i) ∈ Box s L ∩ m s ↔ x i ∈ A := by
    apply eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => localVolume R) (i := i)).eventually
      (ae_restrict_of_ae hA)
  refine ⟨A,?_⟩
  filter_upwards [he] with x hx
  filter_upwards [eventually_all.mpr hx] with s hs
  exact forall_congr' hs

include h

theorem common_limit (hm : Stable m) :
    ∃ Y : Config 2 k → ℝ, ∀ᵐ x ∂configurationVolume (L+1) k,
      Tendsto (fun s => tensor ν s L (m s) x) atTop (𝓝 (Y x)) := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨η,hη,K,hK⟩ := comparison h p
  obtain ⟨A,hA⟩ := stable_tuple L k hm (L+1)
  refine ⟨fun x => if ∀ i, x i ∈ A then Joint.probeScale μ p ^ k * K k x else 0,?_⟩
  filter_upwards [hA,ae_distinct_coordinates (L+1) k] with x hx hd
  have ht := ((ratio_limit h p).pow k).mul
    (tendsto_sampled_moment (ν := ν) hη hK grid k x hd)
  split
  · next ha =>
      refine ht.congr' ?_
      filter_upwards [hx,variance_pos ν p] with s hs hp
      rw [tensor_eq ν _ _ _ p hp,ite_eq_left (hs.mpr ha)]
  · next ha =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx,variance_pos ν p] with s hs hp
      rw [tensor_eq ν _ _ _ p hp,ite_eq_right (mt hs.mp ha)]

theorem envelope :
    ∃ g : Config 2 k → ℝ, MemLp g 2 (configurationVolume (L+1) k) ∧
      ∀ᶠ s in atTop, ∀ (m : Finset Site) (x : Config 2 k),
        Function.Injective x → (∀ i, ‖x i‖ ≤ (L:ℝ)+1) → |tensor ν s L m x| ≤ g x := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨η,hη,K,hK⟩ := comparison h p
  obtain ⟨g,hg,hb⟩ := spinMomentDensity_majorant (ν := ν) hη hK
    (show (0:ℝ) < (L:ℝ)+1 by positivity) k
  let B := |Joint.probeScale μ p ^ k| + 1
  have hB : |Joint.probeScale μ p ^ k| < B := lt_add_one _
  refine ⟨_,hg.const_mul B,?_⟩
  filter_upwards [hb,((ratio_limit h p).pow k).abs.eventually (gt_mem_nhds hB),
    variance_pos ν p] with s hs hB' hp
  intro m x hx hx'
  exact (tensor_bound ν s L m p hp x).trans
    (mul_le_mul hB'.le (hs (grid s) x hx hx') (abs_nonneg _) ((abs_nonneg _).trans hB'.le))

theorem tensor_convergence (hm : Stable m) {s t : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ x : Config 2 k,
      (tensor ν (s n) L (m (s n)) x - tensor ν (t n) L (m (t n)) x)^2
      ∂configurationVolume (L+1) k) atTop (𝓝 0) := by
  obtain ⟨Y,hY⟩ := common_limit h L k hm
  obtain ⟨g,hg,hb⟩ := envelope h L k
  let A := fun n (x : Config 2 k) =>
    tensor ν (s n) L (m (s n)) x - tensor ν (t n) L (m (t n)) x
  have hu : ∀ᶠ n in atTop, ∀ x : Config 2 k, Function.Injective x →
      (∀ i, ‖x i‖ ≤ (L:ℝ)+1) → |A n x| ≤ g x + g x := by
    filter_upwards [hs.eventually hb,ht.eventually hb] with n h₁ h₂
    intro x hx hx'
    exact (abs_sub _ _).trans (add_le_add (h₁ _ x hx hx') (h₂ _ x hx hx'))
  have hlim : Tendsto (fun n => ∫ x, (A n x - (0:ℝ))^2 ∂configurationVolume (L+1) k)
      atTop (𝓝 0) := by
    refine tendsto_sq_error_of_majorant (A := A) (Y := fun _ => 0)
      (fun n => ((tensor_measurable ν (s n) L _ k).sub
        (tensor_measurable ν (t n) L _ k)).aestronglyMeasurable) (hg.add hg) ?_ ?_ ?_
    · filter_upwards [ae_configuration (L+1) k] with x hx
      exact hu.mono fun _ h' => h' x hx.1 hx.2
    · exact hu.mono fun _ h' => (ae_configuration (L+1) k).mono fun x hx => h' x hx.1 hx.2
    filter_upwards [hY] with x hx
    simpa only [sub_self,Function.comp_apply] using (hx.comp hs).sub (hx.comp ht)
  simpa only [A,sub_zero] using hlim

end StressTensor.Local.Grid
