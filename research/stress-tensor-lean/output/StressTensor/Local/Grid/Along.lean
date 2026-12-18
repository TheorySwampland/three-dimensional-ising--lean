module

public import StressTensor.Local.Grid.Main

/-!
The visible set may change with the index independently of the grid
width.  Two sequences need only agree on the limiting decision at
almost every physical point.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

def StableAlong (s : ℕ → ℕ) (m : ℕ → Finset Site) (A : Set (Point 2)) : Prop :=
  ∀ᵐ x ∂volume, ∀ᶠ n in atTop, (grid (s n)).site x ∈ m n ↔ x ∈ A

variable {s t : ℕ → ℕ} {m m' : ℕ → Finset Site} {A A' : Set (Point 2)}

theorem StableAlong.comp (hm : StableAlong s m A) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) : StableAlong (s ∘ a) (m ∘ a) A :=
  hm.mono fun _ hx => ha.eventually hx

theorem StableAlong.inter (hm : StableAlong s m A) (hm' : StableAlong s m' A') :
    StableAlong s (fun n => m n ∩ m' n) (A ∩ A') := by
  filter_upwards [hm,hm'] with x hx hy
  filter_upwards [hx,hy] with n hn hn'
  rw [Finset.mem_inter,hn,hn',Set.mem_inter_iff]

theorem StableAlong.tuple (hm : StableAlong s m A) (R : ℝ) (k : ℕ) :
    ∀ᵐ x ∂configurationVolume R k, ∀ᶠ n in atTop,
      (∀ i, (grid (s n)).site (x i) ∈ m n) ↔ ∀ i, x i ∈ A := by
  have he : ∀ᵐ x ∂configurationVolume R k, ∀ i, ∀ᶠ n in atTop,
      (grid (s n)).site (x i) ∈ m n ↔ x i ∈ A := by
    apply eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => localVolume R) (i := i)).eventually
      (ae_restrict_of_ae hm)
  filter_upwards [he] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  exact forall_congr' hn

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ W Δ) (L k : ℕ)
    (hm : StableAlong s m A) (hm' : StableAlong t m' A)
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)

include h hm hm' hs ht

theorem tensor_along :
    Tendsto (fun n => ∫ x : Config 2 k,
      (tensor ν (s n) L (m n) x - tensor ν (t n) L (m' n) x)^2
      ∂configurationVolume (L+1) k) atTop (𝓝 0) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨η,hη,K,hK⟩ := comparison h p
  obtain ⟨B,hB⟩ := stable_box L
  have hB' : StableAlong id (fun n => Box n L) B := hB
  have h₁ := ((hB'.comp hs).inter hm).tuple (L+1) k
  have h₂ := ((hB'.comp ht).inter hm').tuple (L+1) k
  obtain ⟨g,hg,hb⟩ := envelope h L k
  let F := fun n (x : Config 2 k) => tensor ν (s n) L (m n) x - tensor ν (t n) L (m' n) x
  have hu : ∀ᶠ n in atTop, ∀ x : Config 2 k, Function.Injective x →
      (∀ i, ‖x i‖ ≤ (L:ℝ)+1) → |F n x| ≤ g x + g x := by
    filter_upwards [hs.eventually hb,ht.eventually hb] with n hx hy
    intro x hi hd
    exact (abs_sub _ _).trans (add_le_add (hx _ x hi hd) (hy _ x hi hd))
  have hlim : Tendsto (fun n => ∫ x, (F n x - (0:ℝ))^2 ∂configurationVolume (L+1) k)
      atTop (𝓝 0) := by
    refine tendsto_sq_error_of_majorant (A := F) (Y := fun _ => 0)
      (fun n => ((tensor_measurable ν (s n) L _ k).sub
        (tensor_measurable ν (t n) L _ k)).aestronglyMeasurable) (hg.add hg) ?_ ?_ ?_
    · filter_upwards [ae_configuration (L+1) k] with x hx
      exact hu.mono fun _ h' => h' x hx.1 hx.2
    · exact hu.mono fun _ h' => (ae_configuration (L+1) k).mono fun x hx => h' x hx.1 hx.2
    filter_upwards [h₁,h₂,ae_distinct_coordinates (L+1) k] with x hx hy hd
    have hpt := ((ratio_limit h p).pow k).mul
      (tendsto_sampled_moment (ν := ν) hη hK grid k x hd)
    by_cases hz : ∀ i, x i ∈ B ∩ A
    · have hdif := (hpt.comp hs).sub (hpt.comp ht)
      rw [sub_self] at hdif
      refine hdif.congr' ?_
      filter_upwards [hx,hy,hs.eventually (variance_pos ν p),ht.eventually (variance_pos ν p)]
        with n hw hw' hp hp'
      unfold F
      simp only [Function.comp_apply,id_eq] at hw hw'
      rw [tensor_eq ν _ _ _ p hp,tensor_eq ν _ _ _ p hp',
        ite_eq_left (hw.mpr hz),ite_eq_left (hw'.mpr hz)]
      rfl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx,hy,hs.eventually (variance_pos ν p),ht.eventually (variance_pos ν p)]
      with n hw hw' hp hp'
    unfold F
    simp only [Function.comp_apply,id_eq] at hw hw'
    rw [tensor_eq ν _ _ _ p hp,tensor_eq ν _ _ _ p hp',
      ite_eq_right (mt hw.mp hz),ite_eq_right (mt hw'.mp hz),sub_zero]
  simpa only [F,sub_zero] using hlim

universe u

variable {E : ℕ → Type u} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    (U : ∀ n, Affine.Space (Box (s n) L) →ₗᵢ[ℝ] E n)
    (V : ∀ n, Affine.Space (Box (t n) L) →ₗᵢ[ℝ] E n)
    (hUV : ∀ n x y, ⟪U n x,V n y⟫ = ⟪siteLift (s n) L x,siteLift (t n) L y⟫)

include hUV

theorem lim_masked_along :
    LimL2Bound atTop (fun n => stdGaussian (E n)) (fun n y =>
      density (Affine.prior ν (Box (t n) L))
        (V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m' n))) y -
      density (Affine.prior ν (Box (s n) L))
        (U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m n))) y) 0 := by
  obtain ⟨K,hK,hb⟩ := amplified.{u} ν L 2
  refine limL2Bound_zero (fun n => Affine.prior ν (Box (s n) L))
    (fun n => Affine.prior ν (Box (t n) L))
    (fun n => U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m n)))
    (fun n => V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m' n)))
    (fun n => stdOrthonormalBasis ℝ (E n))
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    one_lt_two hK.le ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
      with n hn hn'
    exact ⟨hb _ hn _ (U n),hb _ hn' _ (V n)⟩
  intro k
  refine (tensor_along h L k hm hm' hs ht).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  exact (spatial_distance ν hn hn' (U := U n) (V := V n) (hUV n) _ _ _ k).symm

theorem tendsto_masked_along :
    Tendsto (fun n => ∫ y, (density (Affine.prior ν (Box (s n) L))
      (U n ∘ Affine.signal (Box (s n) L) (weight ν (s n) (m n))) y -
      density (Affine.prior ν (Box (t n) L))
      (V n ∘ Affine.signal (Box (t n) L) (weight ν (t n) (m' n))) y)^2
      ∂stdGaussian (E n)) atTop (𝓝 0) :=
  integral_tendsto (lim_masked_along h L hm hm' hs ht U V hUV)

end StressTensor.Local.Grid
