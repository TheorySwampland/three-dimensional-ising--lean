module

public import UniqueCFT.Conformal.Diamond.ConeHeat
public import UniqueCFT.Conformal.Diamond.ConePhysical
import Mathlib.Analysis.SpecificLimits.Basic

/-! At each fixed positive time the heat image of a cyclic orbit
is still dense. The scalar cap criterion therefore needs only single
heated local vectors, never sums involving two different heat times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular Domain GNS.Spectrum Filter Set
open scoped Topology InnerProductSpace

variable {R : WightmanFamily 2} {t ρ : ℝ}

/-- The complex-linear realization of the physical heat operator. -/
def heater (R : WightmanFamily 2) (t : ℝ) : GNS.space R →L[ℂ] GNS.space R :=
  continuation (positiveSpectrum R time time_future) (vertical t)

theorem heater_apply (R : WightmanFamily 2) (t : ℝ) (x : GNS.space R) :
    heater R t x = (timeHeat R).T t x := rfl

theorem heater_dense (R : WightmanFamily 2) (ht : 0 < t) : DenseRange (heater R t) := by
  have hs {s : ℝ} (h : 0 < s) : (heater R s).adjoint = heater R s :=
    vertical_selfAdjoint (positiveSpectrum R time time_future) h.le
  have hhalf {x : GNS.space R} {s : ℝ} (h : 0 < s) (hx : heater R s x = 0) :
      heater R (s/2) x = 0 := by
    have hp := half_pos h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right, hs hp, heater_apply, heater_apply,
      ← (timeHeat R).add _ _ hp.le hp.le, add_halves, ← heater_apply, hx, inner_zero_right]
  have hk : LinearMap.ker (heater R t).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    have he (n : ℕ) : heater R (t * (1/2)^n) x = 0 := by
      induction n with
      | zero => simpa only [pow_zero, mul_one] using (show heater R t x = 0 from hx)
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, mul_one_div]
        exact hhalf (by positivity) ih
    have hl : Tendsto (fun n : ℕ => t * (1/2)^n) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul t
      · exact mem_Ioi.mpr (by positivity)
    exact tendsto_nhds_unique ((timeHeat_tendsto R x).comp hl)
      (tendsto_const_nhds.congr fun n => (he n).symm)
  change Dense (LinearMap.range (heater R t).toLinearMap : Set (GNS.space R))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonal_range, hs ht, hk]
  exact Submodule.bot_orthogonal_eq_top

/-- The image of a local operator orbit at a fixed heating time. -/
def heatedOrbit (M : VonNeumannAlgebra (GNS.space R)) (t : ℝ) :
    Submodule ℂ (GNS.space R) where
  carrier := {x | ∃ A ∈ M, heater R t (A (GNS.vacuum R)) = x}
  zero_mem' := ⟨0,zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact ⟨A+B,add_mem ha hb,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨A,ha,rfl⟩
    exact ⟨c • A,M.toStarSubalgebra.smul_mem ha c,
      map_smul (heater R t) c (A (GNS.vacuum R))⟩

theorem heatedOrbit_dense {M : VonNeumannAlgebra (GNS.space R)}
    (hm : Cyclic M (GNS.vacuum R)) (ht : 0 < t) :
    Dense (heatedOrbit M t : Set (GNS.space R)) := by
  apply ((heater_dense R ht).comp hm (heater R t).continuous).mono
  rintro _ ⟨A,rfl⟩
  exact ⟨A.val,A.property,rfl⟩

/-- One radius and one fixed heating time. -/
abbrev probes (R : WightmanFamily 2) (ρ t : ℝ) : Submodule ℂ (GNS.space R) :=
  heatedOrbit (algebra R (-ρ) (2*ρ)) t

theorem probe_mem {A : GNS.space R →L[ℂ] GNS.space R}
    (ha : A ∈ algebra R (-ρ) (2*ρ)) (t : ℝ) :
    (timeHeat R).T t (A (GNS.vacuum R)) ∈ probes R ρ t := ⟨A,ha,rfl⟩

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)
    {L : ℝ} (hL : 0 ≤ L)

include hR in
theorem probes_dense (hρ : 0 < ρ) (ht : 0 < t) :
    Dense (probes R ρ t : Set (GNS.space R)) :=
  heatedOrbit_dense (cyclic_region hR (-ρ) (mul_pos zero_lt_two hρ)) ht

theorem probes_common (hr : 2*ρ ≤ L) (ht : t ∈ Ioc (0:ℝ) 1) :
    (line hμ hR hL).Common (probes R ρ t) := by
  rintro T a ha _ ⟨A,hA,rfl⟩
  have hs := standardAt hμ hR T (hL.trans_lt ha)
  exact (fits R T (hr.trans_lt ha)).heat_mem (fits_dual hμ hR T a ρ) hs.1 hs.2 hA ht

/-- The only scalar data required from the cap construction. -/
def ProbeHeights (ρ : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ A ∈ algebra R (-ρ) (2*ρ), ∃ (b : ℝ) (q : ℝ → ℝ),
    Geometry.Cone.AxisHeights L b q (lineReading (line hμ hR hL)
      ((timeHeat R).T t (A (GNS.vacuum R))))

variable {hμ hR hL} (h : ProbeHeights hμ hR hL ρ)

theorem ProbeHeights.heights (h : ProbeHeights hμ hR hL ρ) (ht : t ∈ Ioc (0:ℝ) 1) :
    (line hμ hR hL).Heights (probes R ρ t) := by
  rintro _ ⟨A,hA,rfl⟩
  exact h t ht A hA

include h

theorem ProbeHeights.separating (hρ : 0 < ρ) (hr : 2*ρ ≤ L) :
    Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R) :=
  dual hμ hR hL (probes_dense hR hρ zero_lt_one) (probes_common hμ hR hL hr ⟨one_pos,le_rfl⟩)
    (h.heights ⟨one_pos,le_rfl⟩)

theorem ProbeHeights.interior (hρ : 0 < ρ) (hr : 2*ρ ≤ L)
    (hc : Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R))
    (ht : t ∈ Ioc (0:ℝ) 1) :
    (line hμ hR hL).InteriorGenerator (coneGroup hR hc) (probes R ρ t) := by
  obtain ⟨_,he⟩ := generator hμ hR hL (probes_dense hR hρ ht.1)
    (probes_common hμ hR hL hr ht) (h.heights ht)
  exact he

end UniqueCFT.Diamond.Future
end
