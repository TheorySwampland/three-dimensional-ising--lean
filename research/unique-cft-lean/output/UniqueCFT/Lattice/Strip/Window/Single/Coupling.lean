module

public import UniqueCFT.Lattice.Strip.Window.Single.Chart
public import UniqueCFT.Lattice.Strip.Window.Single.Representation
public import UniqueCFT.Lattice.Strip.Window.GermExterior
public import UniqueCFT.Lattice.Strip.Window.Observable

/-! A single-copy Hilbert coupling for any exhausting set of plane
sites and any supported local matrix block. The observations are
taken on the same bulk coupling as the magnetic field realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open UniqueCFT.Transfer (germSpace bulkMap)
open Coupling (law limit_law)
open Likelihood (sample sample_law)

abbrev Plane (μ : FieldLaw) := ↥(germSpace μ Set.univ)
abbrev Finite (S V : Finset PlaneSite) := FiberSpace (Pattern S) (Pattern (V \ S))

def embed (μ : FieldLaw) : Plane μ →ₗᵢ[ℝ] Lp ℝ 2 (law μ) :=
  (bulkMap μ).comp (germSpace μ Set.univ).subtypeₗᵢ

def one (μ : FieldLaw) : Plane μ :=
  ⟨(memLp_const (μ := μ.toMeasure) (p := 2) (1 : ℝ)).toLp _,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_const.congr
        (memLp_const (μ := μ.toMeasure) (p := 2) (1 : ℝ)).coeFn_toLp.symm)⟩

theorem one_ae (μ : FieldLaw) : embed μ (one μ) =ᵐ[law μ] fun _ => (1 : ℝ) :=
  (Lp.coeFn_compMeasurePreserving (one μ).val (limit_law μ)).trans
    ((limit_law μ).quasiMeasurePreserving.ae_eq_comp
      (memLp_const (μ := μ.toMeasure) (p := 2) (1 : ℝ)).coeFn_toLp)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)

def observe (n : ℕ) (W : Finset PlaneSite) (f : Pattern W → ℝ) :=
  (draw ν (sample_law r n) W).lift (fun x _ => f x)

theorem observe_ae (n : ℕ) (W : Finset PlaneSite) (f : Pattern W → ℝ) :
    observe r n W f =ᵐ[law μ] fun ω => f (readPattern W (sample r n ω)) :=
  (draw ν (sample_law r n) W).lift_ae _

def coupling : HilbertCoupling (fun n => Finite (S n) (V n)) (Plane μ) (Lp ℝ 2 (law μ)) where
  observation n := (chart ν (hs n)).observation (draw ν (sample_law r n) (V n))
  limit := embed μ
  recover x := by
    let M n := recordSpace (law μ) (Germ.measurable_read r.measure V n)
    let z := embed μ x
    have hu : Tendsto (fun n => (M n).starProjection z) atTop (𝓝 z) :=
      GermLimit.recovery (hV.limit r) x.val x.property
    choose f hf using fun n => recordSpace_read (Germ.measurable_read r.measure V n)
      ((M n).starProjection z) ((M n).starProjection_apply_mem z)
    refine ⟨fun n => Update.encode (chart ν (hs n)) (fun v _ => f n v), hu.congr fun n => ?_⟩
    change (M n).starProjection z = (draw ν (sample_law r n) (V n)).lift
      ((chart ν (hs n)).read (Update.encode (chart ν (hs n)) (fun v _ => f n v)))
    rw [Update.read_encode]
    exact Lp.ext ((hf n).trans (observe_ae r n _ (f n)).symm)

theorem strong_vacuum :
    StrongApproximation (coupling r hs hV).compare (fun n => vacuum ν (hs n)) (one μ) := by
  apply (coupling r hs hV).strong_of_tendsto
  refine tendsto_const_nhds.congr fun n => ?_
  exact Lp.ext ((one_ae μ).trans
    ((chart ν (hs n)).observation_vacuum (draw ν (sample_law r n) (V n))).symm)

theorem read_action {A B : Finset PlaneSite} (h : A ⊆ B)
    (X : Matrix (Pattern A) (Pattern A) ℝ) (u : Finite A B) :
    (chart ν h).read (Fiber.actExterior (Pattern (B \ A)) X u) =
      fun x _ => act ν h X (fun y => (chart ν h).read u y ()) x := by
  have hu : Update.encode (chart ν h) ((chart ν h).read u) = u := by
    apply PiLp.ext
    intro w
    apply PiLp.ext
    intro t
    simp only [Update.encode, Fiber.vector, PiLp.toLp_apply, VacuumChart.read, Prod.mk.eta,
      Equiv.symm_apply_apply]
    exact div_mul_cancel₀ _ ((chart ν h).nonzero _ _)
  have he := Update.read_act (chart ν h) X ((chart ν h).read u)
  rw [hu] at he
  exact he

theorem strong_of_action {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Plane μ →L[ℝ] Plane μ} {K : ℝ} (hb : ∀ n, ‖X n‖ ≤ K)
    (h : ∀ (f : ∀ n, Pattern (V n) → ℝ) (v : Plane μ),
      Tendsto (fun n => observe r n (V n) (f n)) atTop (𝓝 (embed μ v)) →
      Tendsto (fun n => observe r n (V n) (act ν (hs n) (X n) (f n))) atTop
        (𝓝 (embed μ (x v)))) :
    StrongAction (StrongApproximation (coupling r hs hV).compare)
      (fun n => Fiber.actExterior (Pattern (V n \ S n)) (X n)) x := by
  refine ⟨⟨K, fun n => (Fiber.actExterior_norm_le _ _).trans (hb n)⟩, ?_⟩
  intro u v hu
  apply (coupling r hs hV).strong_of_tendsto
  let f n := fun z => (chart ν (hs n)).read (u n) z ()
  have ht := h f v ((coupling r hs hV).strong_iff.mp hu)
  refine ht.congr fun n => ?_
  exact congrArg (draw ν (sample_law r n) (V n)).lift (read_action (hs n) (X n) (u n)).symm

end Single

end UniqueCFT.StripWindow
end
