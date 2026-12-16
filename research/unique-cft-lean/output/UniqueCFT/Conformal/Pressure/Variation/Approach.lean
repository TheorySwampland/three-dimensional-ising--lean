module

public import UniqueCFT.Conformal.Pressure.Variation.Alignment
public import UniqueCFT.Entropy.Pulse.Variation.Subdivide
import Mathlib.Tactic.Linarith

/-! Compactly supported error in a single rail. No bounds on the
Lipschitz constants of the successive approximations occur in the
price. In particular the affine tails need no global lower bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a b t B ε : ℝ}

private theorem near_support {ι : Type} [Preorder ι] {r : RailFamily G.vacuum ι}
    {A : Placement r} {i j : ι} {p w : Profile}
    (e : AlignedPair G A i j a b 0 B p w) (v : Vacuum G.vacuum)
    (hs : ∀ x, x ∉ Icc a b → w x = p x) (he : 0 < ε)
    (ht : B * (∫ x, |p x-w x|) < ε) : A.Near i j ε := by
  refine PatchDensity.near v A e.side e.frame e.first e.last e.unchanged_first e.unchanged_last
    e.density e.old_cut e.new_cut e.low_cut isCompact_Icc e.old_cont e.new_cont
    e.old_gap e.new_gap ?_ he ?_
  · intro x hx
    have h : x + e.origin ∈ Icc a b := by
      by_contra hn
      have h₀ := e.shift x
      rw [hs _ hn,sub_self] at h₀
      exact hx (sub_eq_zero.mp h₀)
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  · simp only [e.shift]
    rwa [integral_add_right_eq_self (fun x => |p x-w x|) e.origin]

variable [TopologicalSpace.SeparableSpace H] {R h τ k : ℝ} {K : Kinematics G}
    {U : Frames G.net G.vacuum h τ k} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam U R} {s : Speed R h τ k} {l p q r l' r' : Path}
    {d : Rejoins c V s} {D : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    {i : Bool} {j m n : Index s p q}

theorem Inside.near_all (hn : Inside j i a b t n) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i))
    (C : CutData K.system) (hd : SidePrices K v c V s)
    (d : Rejoins c V s) (D : RailSchedule G.net G.vacuum R) :
    ∃ B, 0 ≤ B ∧ ∀ z : Index s p q, Inside j i a b t z → z ≤ n →
      ∀ ε : ℝ, 0 < ε → B * (∫ x, |n.val i x - z.val i x|) < ε →
      (placement d he hw D v).Near n z ε := by
  obtain ⟨B,hB,h⟩ := align (u := a) (t := b) (γ := 0) d he hw D v K C hd n i
    (by simpa only [sub_zero,add_zero] using hI)
  refine ⟨B,hB,fun z hz hzn ε hε herr => ?_⟩
  obtain ⟨A⟩ := h z hzn (hz.same_fixed hn) (n.val i) (z.val i) (fun _ => rfl)
  exact near_support A v (fun _ hx => (hz.outside _ hx).trans (hn.outside _ hx).symm) hε herr

theorem Inside.simultaneous (hn : Inside j i a b t n) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i))
    (C : CutData K.system) (hd : SidePrices K v c V s)
    (d : Rejoins c V s) (D : RailSchedule G.net G.vacuum R) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : Index s p q, Inside j i a b t z → z ≤ n →
      (∫ x, |n.val i x - z.val i x|) < η →
      (placement d he hw D v).Near n z ε ∧ (placement d he hw' D v).Near n z ε := by
  obtain ⟨B,hB,h₁⟩ := hn.near_all he hw hI C hd d D
  obtain ⟨B',hB',h₂⟩ := hn.near_all he hw' hI C hd d D
  have hp : 0 < B + B' + 1 := by linarith only [hB,hB']
  refine ⟨ε/(B+B'+1),div_pos hε hp,fun z hz hzn he => ?_⟩
  have ht := (lt_div_iff₀ hp).mp he
  rw [mul_comm] at ht
  have hi : 0 ≤ ∫ x, |n.val i x - z.val i x| := integral_nonneg fun x => abs_nonneg _
  exact ⟨h₁ z hz hzn ε hε ((mul_le_mul_of_nonneg_right
    (by linarith only [hB'] : B ≤ B + B' + 1) hi).trans_lt ht),
    h₂ z hz hzn ε hε ((mul_le_mul_of_nonneg_right
      (by linarith only [hB] : B' ≤ B + B' + 1) hi).trans_lt ht)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
