module

public import UniqueCFT.Lattice.PlaneInnerPreserve
public import UniqueCFT.Lattice.Strip.Window.Single.Generated

/-! Physical update matrices at a mixed endpoint. An update may use
the reference record in the collar. It leaves every recorded bit
unchanged because its core is in the quantum region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Filter MeasureTheory
open Kosaki Mutual QFTModel.Ising3D
open scoped Topology Matrix Matrix.Norms.L2Operator

theorem fixed_patch {A L U : Finset PlaneSite} (s : Patch U)
    (hd : Disjoint A L) (hu : A ∪ L = U) (hl : Disjoint L s.sites) (ν : CriticalState) :
    readOn (split hd hu) (s.generator ν).matrix = (s.generator ν).matrix := by
  ext x y
  rw [readOn_apply, Patch.generator, Update.matrix_apply _ _
    (fun d i => (s.prob_pos ν d i).le) (s.sum_prob ν)]
  by_cases h : (s.divide y).2 = (s.divide x).2
  · exact ite_eq_left (s.fixed_label hd hu hl h.symm)
  rw [ite_eq_right h,ite_self]

open Single

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A L S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    (hd : ∀ n, Disjoint (A n) (L n)) (hu : ∀ n, A n ∪ L n = S n)

def Kept (x : Plane μ →L[ℝ] Plane μ) : Prop :=
  ∃ X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ,
    (∀ n, readOn (split (hd n) (hu n)) (X n) = X n) ∧ Approximates r hs hV X x

theorem kept_update (u : Planar.Patch)
    (hw : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n)
    (hc : ∀ᶠ n in atTop, u.coreSites r.limit.1 n ⊆ A n) :
    Kept r hs hV hd hu (update r u) := by
  let e := fun n => split (hd n) (hu n)
  let Y := fun n => ((fitting r u S n).generator ν).matrix
  let X := fun n => readOn (e n) (Y n)
  have he : ∀ᶠ n in atTop, X n = Y n := by
    filter_upwards [Patch.fit_sites u r.limit.1 hw,hc] with n hfit hn
    have hl : Disjoint (L n) (fitting r u S n).sites := by
      change Disjoint (L n) (Patch.fit u r.limit.1 (S n) n).sites
      rw [←hfit]
      exact (hd n).symm.mono_right hn
    exact fixed_patch (fitting r u S n) (hd n) (hu n) hl ν
  have hb (n : ℕ) : ‖X n‖ ≤ 1 :=
    (norm_readOn_le _ _).trans ((fitting r u S n).generator ν).bound
  have ht := strong_of_action r hs hV (x := update r u) hb (by
    intro f v hf
    refine (update_limit r hs hV u hw f v hf).congr' ?_
    filter_upwards [he] with n hn
    rw [hn])
  refine ⟨X, fun n => readOn_idem _ _,ht,adjoint_action (coupling r hs hV) ht ?_⟩
  intro n
  have ht' : (X n)ᵀ = X n := by
    unfold X Y
    rw [← readOn_transpose,((fitting r u S n).generator ν).symm]
  rw [← MatrixRepresentation.transpose,ht']

theorem kept_read (u : Planar.Patch)
    {f : TemperedField → ℝ} (hf : Measurable[Coupling.localGerm u.window] f)
    (hb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1)
    (hw : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n) :
    Kept r hs hV hd hu (reading u hf hb) := by
  obtain ⟨g,_,ht⟩ := reading_approximation r hs hV u hf hb hw
  exact ⟨_,fun n => readOn_diagonal _ (g n),ht⟩

end UniqueCFT.StripWindow.Mixed
end
