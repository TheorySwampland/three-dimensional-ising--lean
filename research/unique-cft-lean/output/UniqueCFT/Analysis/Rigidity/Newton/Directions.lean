module

public import UniqueCFT.Analysis.Rigidity.Newton.Sector
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring

/-! Choosing transverse coordinates. The four corners of a thin
parallelogram can all be made regular for any nonzero analytic
coefficient. This keeps the endpoints out of the angular zero set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set
open scoped Topology

abbrev Pair := ℝ × ℝ

private def shear (b : Pair) (c : ℝ) (hb : b.2 ≠ 0) (hc : c ≠ 0) : Pair ≃ₗ[ℝ] Pair where
  toFun u := (c*u.1+b.1*u.2,b.2*u.2)
  invFun w := ((w.1-b.1*(w.2/b.2))/c,w.2/b.2)
  left_inv u := by
    change ((c*u.1+b.1*u.2-b.1*(b.2*u.2/b.2))/c,b.2*u.2/b.2) = u
    rw [mul_div_cancel_left₀ _ hb,add_sub_cancel_right,mul_div_cancel_left₀ _ hc]
  right_inv w := by
    change (c*((w.1-b.1*(w.2/b.2))/c)+b.1*(w.2/b.2),b.2*(w.2/b.2)) = w
    rw [mul_div_cancel₀ _ hc,sub_add_cancel,mul_div_cancel₀ _ hb]
  map_add' := by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' := by
    intro r x
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

private theorem hits {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ∀ x, AnalyticAt ℝ g x) {x : E} (hx : g x ≠ 0) (y : E) :
    ∃ᶠ u in 𝓝 y, g u ≠ 0 := by
  by_contra! h
  have ha : AnalyticOnNhd ℝ g univ := fun u _ => hg u
  exact hx (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_univ (𝕜 := ℝ)).isPreconnected (mem_univ y) h (mem_univ x))

private theorem corners {g : Pair → ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    {x : Pair} (hx : g x ≠ 0) :
    ∃ b : Pair, b.2 ≠ 0 ∧ g b ≠ 0 ∧ g (-b) ≠ 0 := by
  have ht : ∃ᶠ u in 𝓝 x, g (-u) ≠ 0 :=
    hits (g := fun u => g (-u)) (fun u => (hg (-u)).comp (f := fun x => -x)
      (x := u) analyticAt_id.neg) (x := -x) (by simpa only [neg_neg] using hx) x
  obtain ⟨a,h₁,h₂⟩ := (ht.and_eventually ((hg x).continuousAt.eventually_ne hx)).exists
  have he : ∃ᶠ u in 𝓝 a, u.2 ≠ 0 :=
    hits (g := Prod.snd) (fun _ => analyticAt_snd) (x := (0,1)) one_ne_zero a
  have hc : ContinuousAt (fun u : Pair => g (-u)) a :=
    (hg (-a)).continuousAt.comp continuousAt_id.neg
  exact (he.and_eventually (((hg a).continuousAt.eventually_ne h₂).and
    (hc.eventually_ne h₁))).exists

theorem directions {g : Pair → ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    (hne : ∃ x, g x ≠ 0) :
    ∃ P : Pair ≃L[ℝ] Pair, ∀ i : Sector,
      g (P (i.point 1 (-1))) ≠ 0 ∧ g (P (i.point 1 1)) ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hb,hp,hm⟩ := corners hg hx
  let L (c : ℝ) (u : Pair) : Pair := (c*u.1+b.1*u.2,b.2*u.2)
  have hh (u : Pair) (hu : u.2 = 1 ∨ u.2 = -1) : ∀ᶠ c in 𝓝 (0:ℝ), g (L c u) ≠ 0 := by
    have hc : Continuous (fun c : ℝ => L c u) :=
      ((continuous_id.mul continuous_const).add continuous_const).prodMk continuous_const
    have hL : g (L 0 u) ≠ 0 := by
      rcases hu with he|he
      · simpa only [L,he,zero_mul,zero_add,mul_one,Prod.mk.eta] using hp
      change g (0*u.1+b.1*u.2,b.2*u.2) ≠ 0
      rw [he,zero_mul,zero_add,mul_neg_one,mul_neg_one]
      exact hm
    exact (hc.tendsto 0).eventually ((hg _).continuousAt.eventually_ne hL)
  have he : ∀ᶠ c in 𝓝 (0:ℝ), ∀ i : Sector,
      g (L c (i.point 1 (-1))) ≠ 0 ∧ g (L c (i.point 1 1)) ≠ 0 := by
    apply eventually_all.mpr
    rintro ⟨i,j⟩
    apply Eventually.and (hh _ _) (hh _ _) <;> cases i <;> cases j <;> simp [Sector.point]
  have hn : ∃ᶠ c in 𝓝 (0:ℝ), c ≠ 0 :=
    hits (g := id) (fun _ => analyticAt_id) (x := 1) one_ne_zero 0
  obtain ⟨c,hc,h⟩ := (hn.and_eventually he).exists
  exact ⟨(shear b c hb hc).toContinuousLinearEquiv,h⟩

end UniqueCFT.Rigidity.Newton
end
