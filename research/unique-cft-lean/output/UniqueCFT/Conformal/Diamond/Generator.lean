module

public import UniqueCFT.Conformal.Diamond.Axis

/-! The translated generator from scalar cone and wedge limits.
The two vertical radii can be chosen independently, so one may shrink
with a field window while the other remains fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Filter
open scoped Topology

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite-radius expression for the special conformal generator. -/
def generator (K : Point 2 → Point 2 → E) (P : Point 2 →ₗ[ℝ] E) (R : ℝ) (x : Point 2) : E :=
  (R^2/2) • P time - R • centered K R x

/-- Scalar wedge convergence suffices even for a vector identity. -/
def WeakWedgeLimit (K : Point 2 → Point 2 → E) (B : Fin 2 → E) (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ i, WedgeLimit (fun x a => F i (K x a)) (F i ∘ B)

/-- Domain-level hypotheses used for the translated generator. They
are all scalar identities or limits in the same separating probes. -/
structure AxisData (U : Set (Point 2)) (L : ℝ) (K : Point 2 → Point 2 → E)
    (D : E) (P : Point 2 →ₗ[ℝ] E) (B : Fin 2 → E) (F : ι → E →ₗ[ℝ] ℝ) : Prop where
  patch : U ∈ 𝓝 time
  probes : Separates F
  quadratic : AxisQuadratic U L K F
  cone : ConeLimit U K D P F
  wedge : WeakWedgeLimit K B F
  height : ∀ x i, HeightReading U K D P x (F i)

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {F : ι → E →ₗ[ℝ] ℝ}
    {B : Fin 2 → E} {Q : Point 2 →ₗ[ℝ] (Point 2 → E)}

private def scalarSlope (φ : E →ₗ[ℝ] ℝ) (Q : Point 2 →ₗ[ℝ] (Point 2 → E)) :
    Point 2 →ₗ[ℝ] (Point 2 → ℝ) :=
  LinearMap.pi fun x => φ.comp ((LinearMap.proj x).comp Q)

private theorem Endpoint.scalar (he : Endpoint U L K D P Q) (φ : E →ₗ[ℝ] ℝ) :
    Endpoint U L (fun x a => φ (K x a)) (φ D) (φ.comp P) (scalarSlope φ Q) := by
  intro x n hn hn' l hl hl'
  obtain ⟨h₁, h₂⟩ := he x n hn hn' l hl hl'
  dsimp only
  constructor
  · rw [h₁, map_sub, map_sub, map_smul]
    rfl
  · rw [h₂, map_sub, map_add, map_neg, map_smul]
    rfl

/-- The radius-independent translation polynomial from the two
endpoint laws and weak wedge convergence. -/
theorem Endpoint.generator_translation (he : Endpoint U L K D P Q)
    (hu : U ∈ 𝓝 time) (hs : Separates F) (hw : WeakWedgeLimit K B F)
    (x : Point 2) {R S : ℝ} (hr : 0 < R) (hR : L < 2*R)
    (hs' : 0 < S) (hS : L < 2*S) :
    generator K P R x = generator K P S 0 - x 0 • D + x 0 • P x -
      (minkowski x x / 2) • P time - x 1 • B 0 - x 2 • B 1 := by
  rw [generator, generator, ← he.slope_eq hu x hr hR, ← he.slope_eq hu 0 hs' hS]
  apply hs
  intro i
  simp only [map_sub, map_add, map_smul]
  exact (he.scalar (F i)).translation hu (hw i) x

/-- Translation of a vertical diamond, calculated from its scalar
height readings and the two endpoint laws on each time line. -/
theorem AxisData.translation (h : AxisData U L K D P B F)
    (x : Point 2) {R S : ℝ} (hr : 0 < R) (hR : L < 2*R)
    (hs : 0 < S) (hS : L < 2*S) :
    generator K P R x = generator K P S 0 - x 0 • D + x 0 • P x -
      (minkowski x x / 2) • P time - x 1 • B 0 - x 2 • B 1 := by
  obtain ⟨Q, he, _⟩ := (h.quadratic.affine h.probes h.cone).endpoint h.patch h.probes h.height
  exact he.generator_translation (inter_mem h.patch smallPatch_mem) h.probes h.wedge
    x hr hR hs hS

/-- The translated-back form for action on a moved window. -/
theorem AxisData.pullback (h : AxisData U L K D P B F)
    (x : Point 2) {R S : ℝ} (hr : 0 < R) (hR : L < 2*R)
    (hs : 0 < S) (hS : L < 2*S) :
    generator K P R (-x) = generator K P S 0 + x 0 • D + x 0 • P x -
      (minkowski x x / 2) • P time + x 1 • B 0 + x 2 • B 1 := by
  have hm : minkowski (-x) (-x) = minkowski x x := by simp [minkowski]
  rw [h.translation _ hr hR hs hS, hm, map_neg]
  simp only [Pi.neg_apply, neg_smul, smul_neg, neg_neg, sub_neg_eq_add]

end UniqueCFT.Diamond
end
