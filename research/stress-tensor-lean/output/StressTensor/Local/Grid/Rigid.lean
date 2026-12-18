module

public import StressTensor.Local.Grid.Rigid.Transfer
public import StressTensor.Local.Grid.Rigid.Global

/-!
Comparison of arbitrarily masked observations in two fixed rigid
frames, at unrelated mesh sizes.  The two masks need only issue the
same decision eventually at almost every physical point.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Rigid

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior Space)
open StressTensor.Affine.Rotated (coord)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {U V : Tensor} {o p : Point 2}
    {s t : ℕ → ℕ} {m m' : ℕ → Finset Site} {L M : ℕ}
    (h : IsMagneticCFTLimit ν z μ W Δ) (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hm : ∀ n, m n ⊆ Box (s n) L) (hm' : ∀ n, m' n ⊆ Box (t n) M)
    (hmv : Matching U V o p s t m m')

include h hU hV hs ht hm hm' hmv

theorem tensor_rotated (k : ℕ) :
    Tendsto (fun n => ∫ x : Config 2 k, (tensor ν (s n) L (m n) (coord U o ∘ x) -
      tensor ν (t n) M (m' n) (coord V p ∘ x))^2) atTop (𝓝 0) := by
  obtain ⟨g,hg,hg'⟩ := global_envelope h L k
  obtain ⟨g',hh,hh'⟩ := global_envelope h M k
  have h₁ := preserving hU o k
  have h₂ := preserving hV p k
  let F := fun n (x : Config 2 k) =>
    tensor ν (s n) L (m n) (coord U o ∘ x) - tensor ν (t n) M (m' n) (coord V p ∘ x)
  let G := fun x : Config 2 k => g (coord U o ∘ x) + g' (coord V p ∘ x)
  have hG : MemLp G 2 volume :=
    (hg.comp_measurePreserving h₁).add (hh.comp_measurePreserving h₂)
  have hx := (generic hU o k).and (generic hV p k)
  have hb : ∀ᶠ n in atTop, ∀ x : Config 2 k, Function.Injective (coord U o ∘ x) →
      Function.Injective (coord V p ∘ x) → |F n x| ≤ G x := by
    filter_upwards [hs.eventually hg',ht.eventually hh'] with n hu hv
    exact fun x hi hi' => (abs_sub _ _).trans (add_le_add (hu _ _ hi) (hv _ _ hi'))
  have hF (n : ℕ) : Measurable (F n) := by
    have h₃ := (tensor_measurable ν (s n) L (m n) k).comp h₁.measurable
    have h₄ := (tensor_measurable ν (t n) M (m' n) k).comp h₂.measurable
    exact h₃.sub h₄
  have he : Tendsto (fun n => ∫ x, (F n x - (0:ℝ))^2) atTop (𝓝 0) := by
    refine tendsto_sq_error_of_majorant (A := F) (Y := fun _ => 0)
      (fun n => (hF n).aestronglyMeasurable)
      hG ?_ ?_ (rotated_limit h hU hV hs ht hm hm' hmv k)
    · exact hx.mono fun x hi => hb.mono fun _ h' => h' x hi.1.injective hi.2.injective
    exact hb.mono fun _ h' => hx.mono fun x hi => h' x hi.1.injective hi.2.injective
  simpa only [F,sub_zero] using he

universe u
variable {E : ℕ → Type u} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    (J : ∀ n, Space (Box (s n) L) →ₗᵢ[ℝ] E n)
    (J' : ∀ n, Space (Box (t n) M) →ₗᵢ[ℝ] E n)
    (hJJ' : ∀ n x y, ⟪J n x,J' n y⟫ =
      ⟪turn hU o (siteLift (s n) L x),turn hV p (siteLift (t n) M y)⟫)

include hJJ'

theorem lim_rotated :
    LimL2Bound atTop (fun n => stdGaussian (E n)) (fun n y =>
      density (prior ν (Box (t n) M))
        (J' n ∘ signal (Box (t n) M) (weight ν (t n) (m' n))) y -
      density (prior ν (Box (s n) L))
        (J n ∘ signal (Box (s n) L) (weight ν (s n) (m n))) y) 0 := by
  obtain ⟨K,hK,hb⟩ := amplified.{u} ν L 2
  obtain ⟨K',hK',hb'⟩ := amplified.{u} ν M 2
  refine limL2Bound_zero (fun n => prior ν (Box (s n) L)) (fun n => prior ν (Box (t n) M))
    (fun n => J n ∘ signal (Box (s n) L) (weight ν (s n) (m n)))
    (fun n => J' n ∘ signal (Box (t n) M) (weight ν (t n) (m' n)))
    (fun n => stdOrthonormalBasis ℝ (E n))
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    (fun _ => Affine.prior_nonneg _ _) (fun _ => Affine.prior_total _ _)
    one_lt_two (add_nonneg hK.le hK'.le) ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
      with n hn hn'
    exact ⟨(hb _ hn _ (J n)).mono (le_add_of_nonneg_right hK'.le),
      (hb' _ hn' _ (J' n)).mono (le_add_of_nonneg_left hK.le)⟩
  intro k
  refine (tensor_rotated h hU hV hs ht hm hm' hmv k).congr fun n => ?_
  exact (distance hU hV o p ν (J := J n) (J' := J' n) (hJJ' n) _ _ _ k).symm

theorem tendsto_rotated :
    Tendsto (fun n => ∫ y, (density (prior ν (Box (s n) L))
      (J n ∘ signal (Box (s n) L) (weight ν (s n) (m n))) y -
      density (prior ν (Box (t n) M))
      (J' n ∘ signal (Box (t n) M) (weight ν (t n) (m' n))) y)^2
      ∂stdGaussian (E n)) atTop (𝓝 0) :=
  integral_tendsto (lim_rotated h hU hV hs ht hm hm' hmv J J' hJJ')

end StressTensor.Local.Grid.Rigid
