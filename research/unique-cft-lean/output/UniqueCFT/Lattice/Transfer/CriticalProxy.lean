module

public import UniqueCFT.Lattice.Transfer.ProxyLimit
public import UniqueCFT.Lattice.Transfer.ProxySquare
public import UniqueCFT.Lattice.Transfer.ProxyCut
import Mathlib.Tactic.Positivity

/-!
# Local representatives of finite plane matrices in the critical state

The operator may depend on a finite piece U of the plane. Its action
on the square-root vacuum is read using any finite observation V ⊇ U.
Only points missed by V enter the error term.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy Mixing Record
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Topology Matrix.Norms.L2Operator

variable {n R : ℕ} {U V : Finset PlaneSite} {o : PlaneSite} {a s D C : ℝ}

def nearCube (o : PlaneSite) (R : ℕ) : Finset Site :=
  Grid.translate (planeEmbed o) (box (2 * R))

theorem mem_nearCube {i : Site} : i ∈ nearCube o R ↔
    latticeRadius (i - planeEmbed o) ≤ 2 * R := IsingI.Harnack.mem_cube

def upperOutside (o : PlaneSite) (R : ℕ) (i : Site) : Prop :=
  0 < i 0 ∧ 2 * R ≤ latticeRadius (i - planeEmbed o)

theorem action_extend (B : Matrix (Pattern U) (Pattern U) ℝ)
    (V : Finset PlaneSite) (σ : BoxConfig n) :
    spinAction (planeBoxLaw n) V B (extendSpin (box n) σ) =
      insertAt (planeBoxLaw n) V B (planeBoxRead σ) := by
  have e : planeRead (extendSpin (box n) σ) = planeBoxRead σ := by
    funext i
    by_cases h : planeEmbed i ∈ box n
    · have h' : planeEmbed i ∈ QFTModel.Ising3D.box n := h
      simp only [planeRead, Function.comp_apply, extendSpin, planeBoxRead, dite_eq_left h,
        dite_eq_left h']
      rfl
    have h' : planeEmbed i ∉ QFTModel.Ising3D.box n := h
    simp only [planeRead, Function.comp_apply, extendSpin, planeBoxRead, dite_eq_right h,
      dite_eq_right h']
  rw [spinAction, e]

theorem finite_cut_proxy (P : ProxyCut n U) (h : BackgroundBound P.exterior P.layout.ends C)
    (B : Matrix (Pattern U) (Pattern U) ℝ) :
    ∃ W : SpinConfiguration → ℝ, SpinLocal (nearCube P.center P.radius) W ∧
      (∀ σ, |W σ| ≤ C ^ 2 * ‖B‖) ∧
      ∀ (T : Finset Site), (∀ i ∈ T, upperOutside P.center P.radius i) →
      ∀ G : SpinConfiguration → ℝ, SpinLocal T G →
        freeAverage n (fun σ => spinAction (planeBoxLaw n) (planeBox n \ U) B σ * G σ) =
          freeAverage n (fun σ => W σ * G σ) := by
  let p : Pattern (∅ : Finset PlaneSite) := fun _ => false
  obtain ⟨W, hw, hb, hp⟩ := P.layout.exists_proxy p B P.exterior_sub P.cut h
  refine ⟨fun σ => W (fun i => σ i.val), ?_, fun σ => hb _, ?_⟩
  · exact fun σ τ he => hw _ _ fun i hi => he i.val (mem_nearCube.mpr (P.local_support hi))
  intro T hT G lg
  let g (σ : BoxConfig n) := G (extendSpin (box n) σ)
  have hg : SpinLocal P.exterior g := by
    intro σ τ he
    apply lg
    intro i hi
    by_cases hbox : i ∈ box n
    · simp only [extendSpin, dite_eq_left hbox]
      exact he ⟨i,hbox⟩ (P.exterior_iff.mpr (hT i hi))
    simp only [extendSpin, dite_eq_right hbox]
  have h' := hp g hg
  simp only [empty_average, empty_vacuum] at h'
  simp only [freeAverage, action_extend]
  refine h'.trans ?_
  apply congrArg (DSS.average (boxJ n) 0)
  funext σ
  have e : (fun i : ↥(box n) => extendSpin (box n) σ i.val) = σ :=
    funext fun i => dite_eq_left i.prop
  change W σ * g σ = W (fun i : ↥(box n) => extendSpin (box n) σ i.val) * g σ
  rw [e]

theorem critical_proxy (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (q : Narrow.Power) {a s D : ℝ}, 0 < a → a ≤ s → 0 < D → 3 * (q.b : ℝ) * s ≤ D →
      ∀ (o : PlaneSite) (R : ℕ), b ≤ R →
      ∀ (U V : Finset PlaneSite), U ⊆ V →
      (∀ i ∈ U, latticeRadius (planeEmbed i - planeEmbed o) ≤ R) →
      (∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s) →
      (∀ i ∈ U, ∀ j : PlaneSite, j ∉ V →
        D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
      ∀ B : Matrix (Pattern U) (Pattern U) ℝ,
      ProxyFor ν (nearCube o R) (upperOutside o R)
        (spinAction (planeLaw ν) (V \ U) B) (C * ‖B‖)
        (2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖) := by
  obtain ⟨b, C, hb, hc, h⟩ := ProxyCut.exists_bound ν
  refine ⟨b, C^2, hb, one_le_pow₀ hc, ?_⟩
  intro q a s D ha has hd hsmall o R hR U V huv hu hs ht B
  refine limit_proxy ν (spinAction_local _ _ B)
    (fun n => spinAction_local (planeBoxLaw n) (V \ U) B)
    (spinAction_tendsto ν Finset.disjoint_sdiff B) ?_
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop V)] with n hn
  let P : ProxyCut n U := ⟨huv.trans hn, o, R, hb.trans hR, hu⟩
  obtain ⟨W, hw, bw, hp⟩ := finite_cut_proxy P (h P hR) B
  refine ⟨W, hw, bw, ?_⟩
  intro T hT G lg bg
  have he : V \ U ⊆ planeBox n \ U :=
    Finset.sdiff_subset_sdiff hn (Finset.Subset.refl U)
  have ht' (i) (hi : i ∈ U) (j) (hj : j ∈ (planeBox n \ U) \ (V \ U)) :
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
    apply ht i hi j
    intro hjv
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr
      ⟨hjv, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2⟩)
  have he' := square_physical B q ha has hd hsmall (huv.trans hn) he hs ht'
  rw [abs_sub_comm, ← hp T hT G lg, freeAverage, freeAverage, ← DSS.average_sub]
  simp only [← sub_mul, action_extend]
  have hC := q.hC
  have hs' := ha.trans_le has
  exact average_pair_le (boxJ n) 0 _ (fun σ => G (extendSpin (box n) σ))
    (fun σ => bg _) (by positivity) he'

end UniqueCFT.Transfer
end
