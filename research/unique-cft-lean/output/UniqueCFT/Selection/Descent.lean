module

public import UniqueCFT.Selection.PassageGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Keep the control between the two quiet windows as well as the
endpoint estimates. No intermediate sample can rise appreciably
above the left window or fall appreciably below the right window. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

structure Descent (M : ℕ → ℝ) (T L : ℕ) (e d : ℝ) (p q : ℕ) : Prop where
  late : T + 2*L ≤ p
  order : p ≤ q
  left : Quiet M p (2*L) (6*(L:ℝ)*e)
  right : Quiet M q (2*L) (6*(L:ℝ)*e)
  fall : d ≤ M p - M q
  ceiling : ∀ n ∈ Icc p q, M n ≤ M p + 6*(L:ℝ)*e
  floor : ∀ n ∈ Icc p q, M q ≤ M n + 6*(L:ℝ)*e

theorem LowerSlope.descent {M : ℕ → ℝ} {T L a b : ℕ} {e d : ℝ}
    (h : LowerSlope M T e) (he : 0 ≤ e) (ha : T ≤ a) (hab : a ≤ b)
    (hdrop : d ≤ M a - M b) (hsmall : 16*(L:ℝ)*e < d) :
    ∃ p q, a ≤ p ∧ q ≤ b ∧ Descent M T L e (d/2) p q := by
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image (Finset.Icc a b) M
    (Finset.nonempty_Icc.mpr hab)
  obtain ⟨hax,hxb⟩ := Finset.mem_Icc.mp hx
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image (Finset.Icc x b) M
    (Finset.nonempty_Icc.mpr hxb)
  obtain ⟨hxy,hyb⟩ := Finset.mem_Icc.mp hy
  have hbig := hdrop.trans (sub_le_sub (hmax a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩))
    (hmin b (Finset.mem_Icc.mpr ⟨hxb,le_rfl⟩)))
  have hlong : x + 16*L < y := by
    by_contra! hshort
    have hu := h.bound he (ha.trans hax) hxy hshort
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hu
    linarith only [hu,hbig,hsmall]
  have hleft (n : ℕ) (hl : x ≤ n) (hr : n ≤ x + 6*L) :
      M x ≤ M n + 6*(L:ℝ)*e ∧ M n ≤ M x := by
    refine ⟨?_,hmax n (Finset.mem_Icc.mpr ⟨hax.trans hl,by omega⟩)⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.bound he (ha.trans hax) hl hr
  have hright (n : ℕ) (hl : y ≤ n + 6*L) (hr : n ≤ y) :
      M n ≤ M y + 6*(L:ℝ)*e ∧ M y ≤ M n := by
    refine ⟨?_,hmin n (Finset.mem_Icc.mpr ⟨by omega,hr.trans hyb⟩)⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.bound he (by omega : T ≤ n) hr hl
  let p := x+4*L
  let q := y-4*L
  obtain ⟨hp,hp'⟩ := hleft p (by omega) (by omega)
  obtain ⟨hq,hq'⟩ := hright q (by omega) (by omega)
  refine ⟨p,q,by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro n hn hn'
    obtain ⟨h₁,h₂⟩ := hleft n (by omega) (by omega)
    exact abs_le.mpr ⟨by linarith only [hp',h₁],by linarith only [hp,h₂]⟩
  · intro n hn hn'
    obtain ⟨h₁,h₂⟩ := hright n (by omega) (by omega)
    exact abs_le.mpr ⟨by linarith only [hq,h₂],by linarith only [hq',h₁]⟩
  · have hp₀ := h.bound he (ha.trans hax) (b := p) (by omega) (d := 4*L) le_rfl
    have hq₀ := h.bound he (a := q) (b := y) (by omega) (by omega) (d := 4*L) (by omega)
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hp₀ hq₀
    linarith only [hp₀,hq₀,hbig,hsmall]
  · rintro n ⟨hn,hn'⟩
    exact (hmax n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).trans hp
  rintro n ⟨hn,hn'⟩
  exact hq.trans (add_le_add_left (hmin n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) _)

variable {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ} {k : ℕ → ℕ}

theorem PotentialControl.subsequence (h : PotentialControl M T L e)
    (hk : Tendsto k atTop atTop) :
    PotentialControl (M ∘ k) (T ∘ k) (L ∘ k) (e ∘ k) :=
  ⟨hk.eventually h.slope,hk.eventually h.nonneg,hk.eventually h.pos,h.small.comp hk⟩

theorem QuietSequence.unindex {t : ℕ → ℝ}
    (h : QuietSequence (M ∘ k) (T ∘ k) (L ∘ k) id t) : QuietSequence M T L k t :=
  ⟨h.time,h.late,h.small,h.flat⟩

theorem PotentialControl.descent (h : PotentialControl M T L e)
    {a b : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hdrop : ∀ᶠ j in atTop, T j ≤ a j ∧ a j ≤ b j ∧
      d ≤ sample (M j) (a j) - sample (M j) (b j)) :
    ∃ p q : ℕ → ℕ, ∀ᶠ j in atTop, a j ≤ p j ∧ q j ≤ b j ∧
      Descent (sample (M j)) (T j) (L j) (e j) (d/2) (p j) (q j) := by
  have ht : Tendsto (fun j => 16*(L j:ℝ)*e j) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using h.small.const_mul 16
  have hh : ∀ᶠ j in atTop, ∃ p q, a j ≤ p ∧ q ≤ b j ∧
      Descent (sample (M j)) (T j) (L j) (e j) (d/2) p q := by
    filter_upwards [h.slope,h.nonneg,hdrop,ht.eventually_lt_const hd] with j hs he hb hm
    exact hs.sample_lower.descent he hb.1 hb.2.1 hb.2.2 hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose! p q hp using hN
  exact ⟨p,q,eventually_atTop.mpr ⟨N,hp⟩⟩

end UniqueCFT.Selection
