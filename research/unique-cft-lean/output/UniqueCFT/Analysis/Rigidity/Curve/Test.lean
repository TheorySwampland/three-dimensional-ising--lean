module

public import UniqueCFT.Analysis.Rigidity.Curve.Monic
public import UniqueCFT.Analysis.Rigidity.Curve.Select

/-! On a regular axis each desired sign is equivalent near zero to
a fixed sign of a monic polynomial with analytic coefficients.
Identically vanishing germs are absorbed by a unit polynomial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Filter Polynomial SignType
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι]

def RegularTest (f : E × ℝ → ℝ) : Prop :=
  (∀ᶠ z in 𝓝 ((0:E),(0:ℝ)), f z = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0

private theorem sign_unit {u : E × ℝ → ℝ} (hu : AnalyticAt ℝ u (0,0))
    (h : u (0,0) ≠ 0) :
    ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)), sign (u z) = sign (u (0,0)) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (hu.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hz =>
      (sign_neg hz).trans (sign_neg h).symm
  exact (hu.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hz =>
    (sign_pos hz).trans (sign_pos h).symm

variable [FiniteDimensional ℝ E]

theorem regular_test {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f (0,0))
    (hr : RegularTest f) (k : SignType) (hx : ∃ᶠ z in 𝓝 ((0:E),(0:ℝ)), sign (f z) = k) :
    ∃ (p : E → ℝ[X]) (j : SignType), MonicFamily p ∧
      ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)), sign (f z) = k ↔ sign ((p z.1).eval z.2) = j := by
  rcases hr with h|h
  · obtain ⟨x,hx',hz⟩ := (hx.and_eventually h).exists
    have hk : k = 0 := hx'.symm.trans (sign_eq_zero_iff.mpr hz)
    refine ⟨fun _ => 1,1,⟨fun _ => analyticAt_const,⟨0,fun _ => natDegree_one⟩,
      fun _ => monic_one,by simp⟩,?_⟩
    filter_upwards [h] with y hy
    rw [hy,hk,sign_zero,eval_one,sign_pos one_pos]
    exact iff_of_true rfl rfl
  obtain ⟨p,hp,u,hu,hn,he⟩ := monic_prepare hf h
  refine ⟨p,sign (u (0,0))*k,hp,?_⟩
  have hh := SignType.mul_self_eq_one_iff.mpr (sign_ne_zero.mpr hn)
  filter_upwards [he,sign_unit hu hn] with y hy hy'
  rw [hy,sign_mul,hy']
  exact ⟨fun h' => by rw [← h',← mul_assoc,hh,one_mul],
    fun h' => by rw [h',← mul_assoc,hh,one_mul]⟩

theorem monic_tests (f : ι → E × ℝ → ℝ) (k : ι → SignType)
    (hf : ∀ i, AnalyticAt ℝ (f i) (0,0)) (hr : ∀ i, RegularTest (f i))
    (hx : ∃ᶠ z in 𝓝 ((0:E),(0:ℝ)), ∀ i, sign (f i z) = k i) :
    ∃ (p : ι → E → ℝ[X]) (j : ι → SignType), (∀ i, MonicFamily (p i)) ∧
      ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)),
        (∀ i, sign (f i z) = k i) ↔ ∀ i, sign ((p i z.1).eval z.2) = j i := by
  choose p j hp he using fun i => regular_test (hf i) (hr i) (k i) (hx.mono fun _ h => h i)
  exact ⟨p,j,hp,(eventually_all.mpr he).mono fun _ hz => forall_congr' hz⟩

end UniqueCFT.Rigidity.Curve
end
