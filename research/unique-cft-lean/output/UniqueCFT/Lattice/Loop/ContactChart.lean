module

public import UniqueCFT.Lattice.Loop.ContactRadius
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A countable system of parameter intervals for the first circular
cut. On each interval the aperture and the inner threshold increase
while the outer threshold and the channel width decrease. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Filter
open scoped Topology

structure Chart where
  l : ℚ
  u : ℚ
  k : ℚ
  a : ℚ
  b : ℚ
  c : ℚ

instance : Countable Chart :=
  Countable.of_equiv (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩,
      fun p => (p.l,p.u,p.k,p.a,p.b,p.c),fun _ => rfl,fun _ => rfl⟩

namespace Chart

def ρ (p : Chart) (q : ℝ) := q+p.k
def low (p : Chart) (q : ℝ) := q+p.a
def high (p : Chart) (q : ℝ) := p.b-q
def width (p : Chart) (q : ℝ) := p.c-q

def Good (p : Chart) (m : ℝ) : Prop :=
  (p.l:ℝ) < p.u ∧ ∀ q ∈ Icc (p.l:ℝ) p.u,
    q ∈ Ioo (1/4:ℝ) (2/3) ∧ 0 < p.ρ q ∧ 200*p.ρ q ≤ lineWidth ∧
      FlankMargin m (p.ρ q) ∧ 5*p.ρ q/4 ≤ p.low q ∧
      p.low q+p.ρ q/4 ≤ p.high q ∧ p.high q ≤ 7*p.ρ q/4 ∧
      p.high q < p.width q ∧ p.width q < 2*p.ρ q

end Chart

private theorem rational_bracket {A : Set ℝ} {q : ℝ} (ho : IsOpen A) (hq : q ∈ A) :
    ∃ l u : ℚ, q ∈ Ioo (l:ℝ) u ∧ Icc (l:ℝ) u ⊆ A := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho q hq
  obtain ⟨l,hl,h₁⟩ := exists_rat_btwn (sub_lt_self q hε)
  obtain ⟨u,h₂,hu⟩ := exists_rat_btwn (lt_add_of_pos_right q hε)
  refine ⟨l,u,⟨h₁,h₂⟩,fun x hx => he ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hl,hx.1],by linarith only [hu,hx.2]⟩

theorem exists_chart (m : ℝ) {q : ℝ} (hq : q ∈ Ioo (1/4:ℝ) (2/3)) :
    ∃ p : Chart, p.Good m ∧ q ∈ Ioo (p.l:ℝ) p.u := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small_flank m)
  have hδ : 0 < min ε (lineWidth/200) := lt_min hε (div_pos lineWidth_pos (by norm_num))
  obtain ⟨k,hk,hk'⟩ := exists_rat_btwn
    (show -q < min ε (lineWidth/200) - q by linarith only [hδ])
  let r (t : ℝ) := t+k
  have hr : 0 < r q := by unfold r; linarith only [hk]
  have hq' : r q < min ε (lineWidth/200) := by unfold r; linarith only [hk']
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn
    (show 5*r q/4-q < 11*r q/8-q by linarith only [hr])
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn
    (show 5*r q/3+q < 7*r q/4+q by linarith only [hr])
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn
    (show 7*r q/4+q < 2*r q+q by linarith only [hr])
  let A := {t : ℝ | t ∈ Ioo (1/4:ℝ) (2/3) ∧ 0 < r t ∧ r t < min ε (lineWidth/200) ∧
    5*r t/4 < t+a ∧ t+a+r t/4 < b-t ∧ b-t < 7*r t/4 ∧ b-t < c-t ∧ c-t < 2*r t}
  have ho : IsOpen A := by
    have hcont : Continuous r := by unfold r; fun_prop
    have hl : IsOpen {t : ℝ | 5*r t/4 < t+a} := isOpen_lt (by fun_prop) (by fun_prop)
    have hu : IsOpen {t : ℝ | t+a+r t/4 < b-t} := isOpen_lt (by fun_prop) (by fun_prop)
    have hv : IsOpen {t : ℝ | b-t < 7*r t/4} := isOpen_lt (by fun_prop) (by fun_prop)
    have hw : IsOpen {t : ℝ | b-t < c-t} := isOpen_lt (by fun_prop) (by fun_prop)
    have hz : IsOpen {t : ℝ | c-t < 2*r t} := isOpen_lt (by fun_prop) (by fun_prop)
    exact isOpen_Ioo.inter ((isOpen_lt continuous_const hcont).inter
      ((isOpen_lt hcont continuous_const).inter (hl.inter (hu.inter (hv.inter (hw.inter hz))))))
  have hA : q ∈ A :=
    ⟨hq,hr,hq',by linarith only [ha],by linarith only [ha',hr,hb],
      by linarith only [hb'],by linarith only [hb',hc],by linarith only [hc']⟩
  obtain ⟨l,u,hl,hu⟩ := rational_bracket ho hA
  refine ⟨⟨l,u,k,a,b,c⟩,⟨hl.1.trans hl.2,?_⟩,hl⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hu ht
  have h₉ : 200*r t ≤ lineWidth := by linarith only [(lt_min_iff.mp h₃).2]
  exact ⟨h₁,h₂,h₉,he ⟨h₂,(lt_min_iff.mp h₃).1⟩,h₄.le,h₅.le,h₆.le,h₇,h₈⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
