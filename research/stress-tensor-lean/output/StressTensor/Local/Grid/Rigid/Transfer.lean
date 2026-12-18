module

public import StressTensor.Local.Grid.Rigid.Pair
import UniqueCFT.Limit.TestChange
public import NonzeroQFT.RegularityOrder

/-!
Ordinary lattice moments in axial units converge to the prescribed
normalized magnetic kernel.  This is a single kernel on all frames.
The proof uses only its Euclidean motion law, at points with distinct
projections in each of the two fixed frames. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Rigid

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Affine.Rotated (coord coord_preserving)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (DistinctAxisProjections ae_distinctAxisProjections)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {k : ℕ} {K : CorrelationKernel}
    {U V : Tensor} {o p : Point 2}

theorem motion (hU : U.transpose * U = 1) (o : Point 2)
    (hK : IsConformallyCovariant Δ K) {x : Config 2 k} (hx : Function.Injective x) :
    K k (coord U o ∘ x) = K k x := by
  have hU' : U.transpose.transpose * U.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hU
  have he := (hK k x hx).1 U.transpose (-U.transpose.mulVec o) 1 hU' one_pos
  simpa only [coord,Function.comp_def,Matrix.mulVec_sub,← sub_eq_add_neg,one_smul,
    Real.one_rpow,one_mul] using he

theorem preserving (hU : U.transpose * U = 1) (o : Point 2) (k : ℕ) :
    MeasurePreserving (fun x : Config 2 k => coord U o ∘ x) volume volume :=
  volume_preserving_pi (f := fun _ : Fin k => coord U o) (fun _ => coord_preserving hU o)

theorem generic (hU : U.transpose * U = 1) (o : Point 2) (k : ℕ) :
    ∀ᵐ x : Config 2 k ∂volume, DistinctAxisProjections (coord U o ∘ x) :=
  (preserving hU o k).quasiMeasurePreserving.ae (ae_distinctAxisProjections k)

theorem raw_limit (h : IsMagneticCFTLimit ν z μ W Δ) (q : NormalizationTest)
    (hK : RepresentsSeparatedMoments μ K) {x : Config 2 k} (hx : DistinctAxisProjections x) :
    Tendsto (fun s => ratio ν q s ^ k *
      spinMomentDensity ν q (mesh s) ((grid s).site ∘ x)) atTop (𝓝 (K k x)) := by
  have hη := (full_scaling_limit_of_weak h.1.1 h.2.1.nonzero q).isSubsequentialScalingLimit
    vanishes
  have ht := ((ratio_limit h q).pow k).mul (tendsto_sampled_moment (ν := ν)
    hη (hK.rescale (Joint.probeScale μ q)⁻¹) grid k x hx)
  have hp : 0 < Joint.probeScale μ q := (full_weak_limit_scale h.1.1 h.2.1.nonzero q).1
  rw [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero k hp.ne')] at ht
  exact ht

def Matching (U V : Tensor) (o p : Point 2) (s t : ℕ → ℕ)
    (m m' : ℕ → Finset Site) : Prop :=
  ∀ᵐ x ∂volume, ∀ᶠ n in atTop,
    (grid (s n)).site (coord U o x) ∈ m n ↔ (grid (t n)).site (coord V p x) ∈ m' n

variable {s t : ℕ → ℕ} {m m' : ℕ → Finset Site} {L M : ℕ}

theorem Matching.tuple (hm : Matching U V o p s t m m') (k : ℕ) :
    ∀ᵐ x : Config 2 k ∂volume, ∀ᶠ n in atTop,
      (∀ i, (grid (s n)).site (coord U o (x i)) ∈ m n) ↔
      (∀ i, (grid (t n)).site (coord V p (x i)) ∈ m' n) := by
  have he : ∀ᵐ x : Config 2 k ∂volume, ∀ i, ∀ᶠ n in atTop,
      (grid (s n)).site (coord U o (x i)) ∈ m n ↔ (grid (t n)).site (coord V p (x i)) ∈ m' n :=
    eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin k => (volume : Measure (Point 2))) (i := i)).eventually hm
  filter_upwards [he] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  exact forall_congr' hn

theorem rotated_limit (h : IsMagneticCFTLimit ν z μ W Δ)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hm : ∀ n, m n ⊆ Box (s n) L) (hm' : ∀ n, m' n ⊆ Box (t n) M)
    (hmv : Matching U V o p s t m m') (k : ℕ) :
    ∀ᵐ x : Config 2 k ∂volume, Tendsto (fun n =>
      tensor ν (s n) L (m n) (coord U o ∘ x) -
      tensor ν (t n) M (m' n) (coord V p ∘ x)) atTop (𝓝 0) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨_,K,hK,hcov,_⟩ := h.2.2.1
  filter_upwards [ae_distinctAxisProjections k,generic hU o k,generic hV p k,hmv.tuple k]
    with x hx hx' hy' hxy
  have hr := ((raw_limit h q hK hx').comp hs).sub ((raw_limit h q hK hy').comp ht)
  rw [motion hU o hcov hx.injective,motion hV p hcov hx.injective,sub_self] at hr
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hr.norm)
  filter_upwards [hxy,hs.eventually (variance_pos ν q),ht.eventually (variance_pos ν q)]
    with n hn hp hp'
  rw [tensor_eq ν _ _ _ q hp,tensor_eq ν _ _ _ q hp',Finset.inter_eq_right.mpr (hm n),
    Finset.inter_eq_right.mpr (hm' n)]
  simp only [Function.comp_apply]
  by_cases he : ∀ i, (grid (s n)).site (coord U o (x i)) ∈ m n
  · rw [ite_eq_left he,ite_eq_left (hn.mp he)]
  rw [ite_eq_right he,ite_eq_right (mt hn.mpr he),sub_self,norm_zero]
  exact norm_nonneg _

end StressTensor.Local.Grid.Rigid
