module

public import NonzeroQFT.AngularOrderingRotation
public import NonzeroQFT.AngularStripGlue
public import NonzeroQFT.OrderedProductGeometry

/-! Complex rotation of ordered endpoint clusters in their native time frame. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT OsterwalderSchraderAxiom Set

/-- The native time coordinate comes first and the two transverse coordinates follow
in increasing coordinate order. -/
def angularClusterFrameReal {k : ℕ} (axis : Fin 3) (Y : Config 2 k) : Fin k → Fin 3 → ℝ :=
  fun a => Fin.cons (Y a axis) (fun b : Fin 2 => Y a (axis.succAbove b))

/-- Rotate in physical coordinates, then express each point in its ordered tube frame. -/
def angularClusterTubePath {k : ℕ} (axis i j : Fin 3) (Y : Config 2 k) (z : ℂ) :
    Fin k → Fin 3 → ℂ :=
  fun a => twoPointTubeCoordinates axis (complexPlaneAction i j z (fun b => (Y a b : ℂ)))

theorem differentiable_angularClusterTubePath {k : ℕ} (axis i j : Fin 3) (Y : Config 2 k) :
    Differentiable ℂ (angularClusterTubePath axis i j Y) := by
  apply differentiable_pi.mpr
  intro a
  exact (differentiable_twoPointTubeCoordinates axis).comp (differentiable_complexPlaneAction i j _)

theorem angularClusterTubePath_ofReal {k : ℕ} (axis : Fin 3) {i j : Fin 3} (hij : i ≠ j)
    (Y : Config 2 k) (α : ℝ) :
    angularClusterTubePath axis i j Y (α : ℂ) =
      fun a b => (angularClusterFrameReal axis (planeConfigRotation i j hij α Y) a b : ℂ) := by
  funext a b
  rw [angularClusterTubePath, complexPlaneAction_ofReal hij]
  exact Fin.cases rfl (fun _ => rfl) b

private theorem twoPointTubeCoordinates_sub (axis : Fin 3) (x y : Fin 3 → ℂ) :
    twoPointTubeCoordinates axis (x - y) = twoPointTubeCoordinates axis x - twoPointTubeCoordinates axis y := by
  funext b
  exact Fin.cases rfl (fun _ => rfl) b

private theorem complexPlaneAction_sub (i j : Fin 3) (z : ℂ) (x y : Fin 3 → ℂ) :
    complexPlaneAction i j z (x - y) = complexPlaneAction i j z x - complexPlaneAction i j z y := by
  funext b
  simp only [complexPlaneAction, Pi.sub_apply]
  split_ifs <;> ring

theorem orderedPointGap_angularClusterTubePath {n : ℕ} (axis i j : Fin 3)
    (Y : Config 2 (n + 1)) (z : ℂ) (b : Fin n) :
    orderedPointGap (angularClusterTubePath axis i j Y z) b =
      twoPointTubeCoordinates axis (complexPlaneAction i j z
        (fun d => ((Y b.succ d - Y b.castSucc d : ℝ) : ℂ))) := by
  simp only [orderedPointGap, angularClusterTubePath, ← twoPointTubeCoordinates_sub,
    ← complexPlaneAction_sub, Complex.ofReal_sub]
  rfl

private theorem coordinateTubeMargin_angularClusterPoint_first {i j : Fin 3} (hij : i ≠ j)
    (x : Point 2) (z : ℂ) (hx : 0 ≤ (planeRotation i j z.re).mulVec x i) :
    coordinateTubeMargin 0 (twoPointTubeCoordinates i (complexPlaneAction i j z (fun b => (x b : ℂ)))) =
      (planeRotation i j z.re).mulVec x i * Real.exp (-|z.im|) := by
  conv_lhs => rw [← Complex.re_add_im z]
  exact coordinateTubeMargin_twoPointAngularChart hij x z.re z.im hx

/-- The angular margin formula (A20) works with either member of the rotation plane
as the time axis. -/
theorem coordinateTubeMargin_angularClusterPoint {axis i j : Fin 3} (hij : i ≠ j)
    (haxis : axis = i ∨ axis = j) (x : Point 2) (z : ℂ)
    (hx : 0 ≤ (planeRotation i j z.re).mulVec x axis) :
    coordinateTubeMargin 0 (twoPointTubeCoordinates axis (complexPlaneAction i j z (fun b => (x b : ℂ)))) =
      (planeRotation i j z.re).mulVec x axis * Real.exp (-|z.im|) := by
  rcases haxis with hi | hj
  · subst axis
    exact coordinateTubeMargin_angularClusterPoint_first hij x z hx
  · subst axis
    have hx' : 0 ≤ (planeRotation j i (-z).re).mulVec x j := by
      simpa only [Complex.neg_re, planeRotation_swap_apply hij] using hx
    rw [← complexPlaneAction_swap hij z,
      coordinateTubeMargin_angularClusterPoint_first hij.symm x (-z) hx',
      Complex.neg_re, Complex.neg_im, abs_neg, planeRotation_swap_apply hij]

/-- Uniform real clearance gives a quantitative tube margin for the first point and
every successive gap of the rotated cluster. -/
theorem angularClusterTubePath_margin {n : ℕ} {axis i j : Fin 3} (hij : i ≠ j)
    (haxis : axis = i ∨ axis = j) {Y : Config 2 (n + 1)} {z : ℂ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hY : AngularClusterMargin axis γ (planeConfigRotation i j hij z.re Y)) :
    γ * Real.exp (-|z.im|) ≤ coordinateTubeMargin 0 (angularClusterTubePath axis i j Y z 0) ∧
    ∀ b : Fin n, γ * Real.exp (-|z.im|) ≤
      coordinateTubeMargin 0 (orderedPointGap (angularClusterTubePath axis i j Y z) b) := by
  have hzero : γ ≤ (planeRotation i j z.re).mulVec (Y 0) axis := hY.1 0
  refine ⟨?_, fun b => ?_⟩
  · rw [angularClusterTubePath,
      coordinateTubeMargin_angularClusterPoint hij haxis _ z (hγ.trans hzero)]
    exact mul_le_mul_of_nonneg_right hzero (Real.exp_pos _).le
  · have hgap : γ ≤ (planeRotation i j z.re).mulVec (Y b.succ - Y b.castSucc) axis := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      exact hY.2 b.castSucc b.succ Fin.castSucc_lt_succ
    rw [orderedPointGap_angularClusterTubePath]
    change γ * _ ≤ coordinateTubeMargin 0 (twoPointTubeCoordinates axis
      (complexPlaneAction i j z (fun d => (((Y b.succ - Y b.castSucc) d : ℝ) : ℂ))))
    rw [coordinateTubeMargin_angularClusterPoint hij haxis _ z (hγ.trans hgap)]
    exact mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le

theorem angularClusterTubePath_mem_orderedPointTube {n : ℕ} {axis i j : Fin 3} (hij : i ≠ j)
    (haxis : axis = i ∨ axis = j) {Y : Config 2 (n + 1)} {z : ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hY : AngularClusterMargin axis γ (planeConfigRotation i j hij z.re Y)) :
    angularClusterTubePath axis i j Y z ∈ orderedPointTube n 0 := by
  obtain ⟨h₀, hgap⟩ := angularClusterTubePath_margin hij haxis hγ.le hY
  have hp : 0 < γ * Real.exp (-|z.im|) := mul_pos hγ (Real.exp_pos _)
  refine ⟨?_, fun b => hp.trans_le (hgap b)⟩
  simpa only [zero_div] using hp.trans_le h₀

/-- A real angular interval of positive ordered clusters lifts to the full vertical
strip in the ordered point tube. -/
theorem mapsTo_angularClusterTubePath_orderedPointTube {n : ℕ} {axis i j : Fin 3} (hij : i ≠ j)
    (haxis : axis = i ∨ axis = j) {Y : Config 2 (n + 1)} {center r γ : ℝ} (hγ : 0 < γ)
    (hY : ∀ α : ℝ, |α - center| < r → AngularClusterMargin axis γ (planeConfigRotation i j hij α Y)) :
    MapsTo (angularClusterTubePath axis i j Y) (angularVerticalStrip center r) (orderedPointTube n 0) :=
  fun _ hz => angularClusterTubePath_mem_orderedPointTube hij haxis hγ
    (hY _ (mem_angularVerticalStrip.mp hz))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
