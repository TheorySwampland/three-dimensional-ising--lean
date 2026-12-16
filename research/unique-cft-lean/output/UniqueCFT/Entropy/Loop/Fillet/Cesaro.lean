module

public import UniqueCFT.Entropy.Loop.Fillet.Margin
public import UniqueCFT.Entropy.Loop.Fillet.Slide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cut and the platform move by opposite amounts. A long
finite telescope leaves just one short interval at the interior
edge, where both sides contain the same large half disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Filter Set MeasureTheory TwoSided


theorem platform_cesaro {S : Finset Site → ℝ} {B K R D ε : ℝ}
    (hs : Submodular S) (hm : SiteBound S B) (hex : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hR : 0 < R) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ M : ℝ, ∃ l q h : ℝ, max M T < l ∧ max M T < q ∧
      max M T < h ∧ D < h ∧
      (∫ y in Ioc 0 D, ∫ x in Ioc (-l) (-T),
        P S (l-R) (q+R) h y (x+R) - P S l q h y x) ≤ ε := by
  let δ := ε/(4*D*R)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ*D*R < ε/2 := by unfold δ; field_simp; linarith only [he]
  obtain ⟨b,hb,hp⟩ := small_half hK hh hδ
  filter_upwards [eventually_ge_atTop (b+R)] with T ht M
  let m := max M T + b + D + 1
  have hm₁ : max M T < m := by unfold m; linarith only [hb,hD]
  have hm₂ : T+b ≤ m := by unfold m; linarith only [le_max_right M T,hD]
  have hm₃ : D+b ≤ m := by unfold m; linarith only [le_max_right M T,ht,hb,hR]
  have hm₄ : 0 < m := by linarith only [hm₃,hD,hb]
  let F := fun l q => total S l q m D T R
  have hF (l q : ℝ) (hl : m ≤ l) (hq : m ≤ q) : |F l q| ≤ B*b*D + (δ*D)*l :=
    total_bound hs hm hex hD hR hb hδ.le hp ht (hm₂.trans hl) (hm₄.le.trans hq) hm₃
  obtain ⟨l,q,hl,hq,hsum⟩ := slide hR (mul_nonneg hδ.le hD.le) hsmall F hF
  refine ⟨l,q,m,hm₁.trans_le hl,hm₁.trans_le hq,hm₁,by linarith only [hm₃,hb],?_⟩
  have he' := margin_bound hs hm hex hD hR hb hp ht (hm₂.trans hl) (hm₄.le.trans hq) hm₃
  rw [block_compare hm hR.le (by linarith only [hm₂,hl,hb] : T ≤ l)]
  unfold F at hsum
  linarith only [hsum,(abs_le.mp he').2,hsmall,he]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
