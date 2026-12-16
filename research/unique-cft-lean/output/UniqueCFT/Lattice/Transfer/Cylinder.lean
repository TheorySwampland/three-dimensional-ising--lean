module

public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Lattice.Transfer.Sides
public import UniqueCFT.Field.Coupling.DenseUniv
import Mathlib.Tactic.Linarith

/-!
# Local cylinders on a common coupling

Finite spin supports are contained in the physical supports of the
selected smooth probes. No extra lattice layer is added.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Coupling Entropy.Transfer Mixing
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {k : ℕ} {V : Set (Point 2)}

def cylinderTest (f : Fin k → RealTest) (G : (Fin k → ℝ) → ℝ)
    (ω : TemperedField) := G (fun i => ω (f i))

theorem continuous_cylinderTest (f : Fin k → RealTest)
    {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) : Continuous (cylinderTest f G) :=
  hG.comp (continuous_pi fun _ => continuous_eval_const _)

def boundedCylinder (f : Fin k → RealTest) {G : (Fin k → ℝ) → ℝ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C) :
    BoundedContinuousFunction TemperedField ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_, continuous_cylinderTest f hG⟩ (C + C)
    (fun x y => by
      change dist (G _) (G _) ≤ C + C
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (hC _) (hC _)))

theorem cylinder_support (ν : CriticalState) (p : NormalizationTest)
    {b : ℝ} (hb : 0 < b) (f : Fin k → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) (G : (Fin k → ℝ) → ℝ) :
    ∃ T : Finset Site, (∀ j ∈ T, latticePoint b j ∈ V) ∧
      SpinLocal T (fun τ => cylinderTest f G (normalizedMagnetization ν p b τ)) := by
  choose A ha hl using fun i => exists_spin_local ν p hb (hf i).1
  refine ⟨Finset.univ.biUnion A, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact (hf i).2 (ha i j hi)
  intro x y he
  refine congrArg G (funext fun i => hl i x y ?_)
  exact fun j hj => he j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)

namespace Realization

variable (r : Realization ν p a μ)

theorem cylinder (f : Fin k → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V)
    {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C)
    {v : Lp ℝ 2 μ.toMeasure} (hv : v =ᵐ[μ.toMeasure] cylinderTest f G) :
    ∃ (T : ℕ → Finset Site) (F : ℕ → SpinConfiguration → ℝ) (u : ℕ → Lp ℝ 2 (law μ)),
      (∀ n, ∀ j ∈ T n, latticePoint (a n) j ∈ V) ∧
      (∀ n, SpinLocal (T n) (F n)) ∧ (∀ n τ, |F n τ| ≤ C) ∧
      Tendsto u atTop (𝓝 (bulkMap μ v)) ∧
      ∀ n, u n =ᵐ[law μ] fun ω => F n (r.spin n ω) := by
  choose T ht hl using fun n => cylinder_support ν p (r.limit.1.1 n) f hf G
  let g := boundedCylinder f hG hC
  refine ⟨T, fun n τ => g (normalizedMagnetization ν p (a n) τ),
    fun n => boundedSample (law μ) (r.measurable_field n) g,
    ht, hl, fun _ _ => hC _, r.sample_limit g hv, ?_⟩
  exact fun n => boundedSample_ae (r.measurable_field n) g

theorem bulk_approx {b : Lp ℝ 2 μ.toMeasure}
    (hb : b ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) :
    Narrow.Germ.BulkApprox a r.spin V (bulkMap μ b) := by
  intro ε hε
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ := exists_cylinder V hb (half_pos hε)
  obtain ⟨T, F, u, ht, hl, _, hu, he⟩ := r.cylinder f hf hG hC hv
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos hε)] with n hn
  refine ⟨T n, F n, u n, ht n, hl n, he n, ?_⟩
  refine (dist_triangle _ (bulkMap μ v) _).trans ?_
  rw [LinearIsometry.dist_map, dist_comm v b]
  exact (add_le_add hn.le hd).trans_eq (add_halves ε)

end Realization
end UniqueCFT.Transfer
end
