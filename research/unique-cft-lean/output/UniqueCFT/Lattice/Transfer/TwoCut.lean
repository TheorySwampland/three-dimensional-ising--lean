module

public import UniqueCFT.Lattice.Transfer.TwoBox
public import UniqueCFT.Lattice.Transfer.TwoSided
public import UniqueCFT.Lattice.Transfer.MatrixSquare

/-!
# Two-sided insertion measured on one bounded spin block

The operator acts at time zero. Both exterior tests use positive
coordinates, the second one after reflection through time zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Mixing Record
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {U E : Finset PlaneSite} {C : ℝ}
    {F G : SpinConfiguration → ℝ} {T H : Finset Site}
    (P : ProxyCut n U) (B : Matrix (Pattern U) (Pattern U) ℝ)

def localInsertion (σ : SpinConfiguration) :=
  P.layout.proxy noPattern B P.exterior (fun i => σ i.val)

theorem localInsertion_extend (σ : BoxConfig n) : localInsertion P B (extendSpin (box n) σ) =
    P.layout.proxy noPattern B P.exterior σ := by
  unfold localInsertion
  exact congrArg _ (funext fun i : ↥(box n) => dite_eq_left i.prop)

theorem localInsertion_local : SpinLocal (nearCube P.center P.radius) (localInsertion P B) :=
  fun _ _ he => P.layout.proxy_local noPattern B P.exterior_sub P.cut _ _
    fun i hi => he i.val (mem_nearCube.mpr (P.local_support hi))

theorem localInsertion_bound (h : BackgroundBound P.exterior P.layout.ends C)
    (σ : SpinConfiguration) : |localInsertion P B σ| ≤ C^2 * ‖B‖ :=
  P.layout.proxy_bound noPattern B P.exterior_sub P.cut h _

theorem reflect_extend (σ : BoxConfig n) :
    reflectSpin (extendSpin (box n) σ) = extendSpin (box n) (reverse n σ) := by
  funext i
  have he := reflectSite_mem_box_iff 0 n i
  by_cases hi : i ∈ box n
  · simp only [reflectSpin, extendSpin, dite_eq_left (he.mpr hi), dite_eq_left hi]
    rfl
  simp [reflectSpin, extendSpin, hi, he]

theorem restrict_local (ht : ∀ i ∈ T, upperOutside P.center P.radius i) (lf : SpinLocal T F) :
    SpinLocal P.exterior (fun σ => F (extendSpin (box n) σ)) := by
  intro σ τ he
  apply lf
  intro i hi
  by_cases hbox : i ∈ box n
  · simp only [extendSpin, dite_eq_left hbox]
    exact he ⟨i,hbox⟩ (P.exterior_iff.mpr (ht i hi))
  simp only [extendSpin, dite_eq_right hbox]

def freeError (n : ℕ) (F f : SpinConfiguration → ℝ) :=
  Real.sqrt (freeAverage n (fun σ => (F σ - f σ) * (F (reflectSpin σ) - f σ)))

theorem insertion_full (he : E ⊆ planeBox n \ U)
    (ht : ∀ i ∈ T, upperOutside P.center P.radius i)
    (hh : ∀ j ∈ H, upperOutside P.center P.radius j)
    (lf : SpinLocal T F) (lg : SpinLocal H G)
    (hg : ∀ σ, |G σ| ≤ 1) (f g : Pattern U → Pattern E → ℝ)
    (hf : ∀ u e, |f u e| ≤ 1) :
    |freeAverage n (fun σ => F σ * localInsertion P B σ * G (reflectSpin σ)) -
      freeAverage n (fun σ => planeTest f σ *
        planeAction (planeBoxLaw n) (planeBox n \ U) B g σ)| ≤
      ‖B‖ * (freeError n F (planeTest f) + freeError n G (planeTest g)) := by
  let f' u m := f u (restrictPattern he m)
  let g' u m := g u (restrictPattern he m)
  have hx := P.layout.insertion_error P.exterior_sub B (restrict_local P ht lf)
    (restrict_local P hh lg) (fun σ => hg _) f' g' (fun _ _ => hf _ _)
  simp only [freeError, freeAverage, localInsertion_extend, reflect_extend, planeTest_extend,
    planeAction_extend]
  exact hx

theorem insertion_truncated (q : Narrow.Power) {a s D : ℝ} (ha : 0 < a)
    (has : a ≤ s) (hD : 0 < D) (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (he : E ⊆ planeBox n \ U)
    (hs : ∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s)
    (hfar : ∀ i ∈ U, ∀ j ∈ (planeBox n \ U) \ E,
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ))
    (ht : ∀ i ∈ T, upperOutside P.center P.radius i)
    (hh : ∀ j ∈ H, upperOutside P.center P.radius j)
    (lf : SpinLocal T F) (lg : SpinLocal H G)
    (hg : ∀ σ, |G σ| ≤ 1) (f g : Pattern U → Pattern E → ℝ)
    (hf : ∀ u e, |f u e| ≤ 1) (hg' : ∀ u e, |g u e| ≤ 1) :
    |freeAverage n (fun σ => F σ * localInsertion P B σ * G (reflectSpin σ)) -
      freeAverage n (fun σ => planeTest f σ *
        planeAction (planeBoxLaw n) E B g σ)| ≤
      ‖B‖ * (freeError n F (planeTest f) + freeError n G (planeTest g)) +
        2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖ :=
  (abs_sub_le _ _ _).trans (add_le_add (insertion_full P B he ht hh lf lg hg f g hf)
    (planeAction_gap B q ha has hD hsmall P.inside he hs hfar hf hg'))

end UniqueCFT.Transfer
end
