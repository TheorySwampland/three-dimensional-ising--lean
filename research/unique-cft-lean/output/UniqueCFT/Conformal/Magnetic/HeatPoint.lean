module

public import UniqueCFT.Conformal.Magnetic.HeatKernel

/-! The heated magnetic point. A sequence of normalized spatial
windows defines a canonical vector. All other positive unit windows
give the same vector in the strong Hilbert space topology. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum ClosedSubmodule
open scoped Topology InnerProductSpace

variable {ι : Type*} {l : Filter ι}

private theorem tendsto_of_joint_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ι → V} {v : ℕ → V} {x : V} {c : ℝ}
    (hu : Tendsto (fun i => ⟪u i, u i⟫_ℝ) l (𝓝 c))
    (hv : Tendsto (fun j => ⟪v j, v j⟫_ℝ) atTop (𝓝 c))
    (hp : Tendsto (fun p : ι × ℕ => ⟪u p.1, v p.2⟫_ℝ) (l ×ˢ atTop) (𝓝 c))
    (ht : Tendsto v atTop (𝓝 x)) : Tendsto u l (𝓝 x) := by
  have hd : Tendsto (fun p : ι × ℕ => dist (u p.1) (v p.2)) (l ×ˢ atTop) (𝓝 0) := by
    have h := (((hu.comp tendsto_fst).add (hv.comp tendsto_snd)).sub (hp.const_mul 2)).sqrt
    rw [← two_mul, sub_self, Real.sqrt_zero] at h
    refine h.congr fun p => ?_
    change Real.sqrt (⟪u p.1,u p.1⟫_ℝ + ⟪v p.2,v p.2⟫_ℝ - 2 * ⟪u p.1,v p.2⟫_ℝ) =
      dist (u p.1) (v p.2)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_sub_right_comm,
      ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A,ha,B,hb,he⟩ := eventually_prod_iff.mp (hd.eventually_lt_const (half_pos hε))
  obtain ⟨j,hj,hdj⟩ := (hb.and (Metric.tendsto_nhds.mp ht _ (half_pos hε))).exists
  filter_upwards [ha] with i hi
  exact (dist_triangle _ (v j) _).trans_lt ((add_lt_add (he hi hj) hdj).trans_eq (add_halves _))

def pointTrial (n : ℕ) := standardTrial (HeatField.scale n) (HeatField.scale_mem n).1

theorem pointTrial_unit (n : ℕ) : UnitTrial (pointTrial n) (HeatField.scale n) :=
  standardTrial_unit _ _

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {s t : ℝ}

/-- The positive-time smearing of a spatial magnetic point. -/
def heatPoint (t : ℝ) : GNS.space R :=
  limUnder atTop fun n => (timeHeat R).T t (magneticVector P hμ hK hR (pointTrial n))

theorem tendsto_magnetic_pair (hs : 0 < s) (ht : 0 < t)
    {r d : ι → ℝ} {u v : ι → trials} (hu : ∀ i, UnitTrial (u i) (r i))
    (hv : ∀ i, UnitTrial (v i) (d i)) (hr : Tendsto r l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => ⟪(timeHeat R).T s (magneticVector P hμ hK hR (u i)),
      (timeHeat R).T t (magneticVector P hμ hK hR (v i))⟫_ℝ) l (𝓝 (radial K (s+t))) := by
  have hp := add_pos hs ht
  exact (UnitTrial.tendsto_heatKernel hμ hK hp hu hv hr hd).congr fun _ =>
    (magnetic_pair P hμ hK hR hs.le ht.le hp _ _).symm

theorem pointTrial_limit (ht : 0 < t) :
    Tendsto (fun n => (timeHeat R).T t (magneticVector P hμ hK hR (pointTrial n)))
      atTop (𝓝 (heatPoint P hμ hK hR t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchy_of_inner_pairs (c := radial K (t+t))
  rw [← prod_atTop_atTop_eq]
  exact tendsto_magnetic_pair P hμ hK hR ht ht (fun i => pointTrial_unit i.1)
    (fun i => pointTrial_unit i.2) (HeatField.scale_tendsto.comp tendsto_fst)
    (HeatField.scale_tendsto.comp tendsto_snd)

theorem heatPoint_limit (ht : 0 < t) {r : ι → ℝ} {u : ι → trials}
    (hu : ∀ i, UnitTrial (u i) (r i)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => (timeHeat R).T t (magneticVector P hμ hK hR (u i)))
      l (𝓝 (heatPoint P hμ hK hR t)) := by
  refine tendsto_of_joint_inner (tendsto_magnetic_pair P hμ hK hR ht ht hu hu hr hr)
    (tendsto_magnetic_pair P hμ hK hR ht ht pointTrial_unit pointTrial_unit
      HeatField.scale_tendsto HeatField.scale_tendsto) ?_ (pointTrial_limit P hμ hK hR ht)
  exact tendsto_magnetic_pair P hμ hK hR ht ht (fun i => hu i.1) (fun i => pointTrial_unit i.2)
    (hr.comp tendsto_fst) (HeatField.scale_tendsto.comp tendsto_snd)

theorem heatPoint_inner (hs : 0 < s) (ht : 0 < t) :
    ⟪heatPoint P hμ hK hR s,heatPoint P hμ hK hR t⟫_ℝ = radial K (s+t) :=
  tendsto_nhds_unique ((pointTrial_limit P hμ hK hR hs).inner (𝕜 := ℝ)
    (pointTrial_limit P hμ hK hR ht))
    (tendsto_magnetic_pair P hμ hK hR hs ht pointTrial_unit pointTrial_unit
      HeatField.scale_tendsto HeatField.scale_tendsto)

theorem heatPoint_norm (ht : 0 < t) :
    ‖heatPoint P hμ hK hR t‖^2 = radial K (t+t) :=
  (real_inner_self_eq_norm_sq _).symm.trans (heatPoint_inner P hμ hK hR ht ht)

theorem heatPoint_ne_zero (ht : 0 < t) : heatPoint P hμ hK hR t ≠ 0 := by
  intro he
  have hp := TwoPoint.radial_pos hμ hK (add_pos ht ht)
  rw [← heatPoint_norm P hμ hK hR ht, he, norm_zero] at hp
  norm_num at hp

theorem heatPoint_add (hs : 0 ≤ s) (ht : 0 < t) :
    heatPoint P hμ hK hR (s+t) = (timeHeat R).T s (heatPoint P hμ hK hR t) := by
  have hu := ((timeHeat R).T s).continuous.tendsto (heatPoint P hμ hK hR t)
  exact tendsto_nhds_unique (pointTrial_limit P hμ hK hR (add_pos_of_nonneg_of_pos hs ht))
    ((hu.comp (pointTrial_limit P hμ hK hR ht)).congr fun _ => ((timeHeat R).add s t hs ht.le _).symm)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
