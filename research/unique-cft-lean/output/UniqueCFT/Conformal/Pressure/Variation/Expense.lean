module

public import UniqueCFT.Conformal.Pressure.Variation.Alignment
public import UniqueCFT.Entropy.Pulse.Variation.Finite
import Mathlib.Tactic.Linarith

/-! Finiteness is transported across an arbitrary outward change
before any segment is identified by its exterior. Only the density
at the larger pair is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path}

theorem index_shoulder (he : Path.endpoint p = Path.endpoint q) (j : Index s p q) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k p i - ε ≤ x →
      j.val i x = curve s p i x := by
  rcases j.property with hj|hj
  · exact hj.near i
  · exact near_of_endpoint hj he i

theorem index_agree (he : Path.endpoint p = Path.endpoint q) (j m : Index s p q) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k p i - ε ≤ x →
      j.val i x = m.val i x := by
  obtain ⟨e,he',heq⟩ := index_shoulder he j i
  obtain ⟨f,hf,hfq⟩ := index_shoulder he m i
  refine ⟨min e f,lt_min he' hf,fun x hx => ?_⟩
  exact (heq x (hx.imp (fun h => h.trans (min_le_left _ _))
    (fun h => (sub_le_sub_left (min_le_left _ _) _).trans h))).trans
    (hfq x (hx.imp (fun h => h.trans (min_le_right _ _))
      (fun h => (sub_le_sub_left (min_le_right _ _) _).trans h))).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {U : Frames G.net G.vacuum h τ k} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam U R} {v : Vacuum G.vacuum}

theorem SidePrices.finiteMoves (hd : SidePrices K v c V s) (C : CutData K.system)
    (d : Rejoins c V s) (D : RailSchedule G.net G.vacuum R) : FiniteMoves d D v := by
  intro l p q r he hw j m i hjm hfix
  obtain ⟨ε,hε,ha⟩ := index_agree he j m i
  have hs : Icc ε (offset R h τ k p i - ε) ⊆ Ioo 0 (offset R h τ k p i) :=
    fun _ hx => ⟨hε.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hε)⟩
  obtain ⟨B,_,hb⟩ := hd.on_pair he hw m i _ isCompact_Icc (subinterval R h τ k l p i hs)
  have h₁ := moving_eq d he hw D v hfix
  have h₂ : (family d he hw D v).fixed i j = (family d he hw D v).fixed i m :=
    congrArg (fun Y => join Y (family d he hw D v).cap) h₁
  rw [Placement.expense_move _ v i hjm h₁]
  change chargeAt G.vacuum ((family d he hw D v).moving i j)
    ((family d he hw D v).moving i m)
    (join ((family d he hw D v).fixed i j) (c.station V l p r).both) ≠ ⊤
  rw [h₂,← (feeFrame K v V i).preserve]
  change chargeAt G.vacuum
    ((feeFrame K v V i).map (Capped.moving G.net (pair he hw j).val i))
    ((feeFrame K v V i).map (Capped.moving G.net (pair he hw m).val i)) _ ≠ ⊤
  rw [feeFrame_cut K v V C,feeFrame_cut K v V C]
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  refine hb.between isCompact_Icc (feeProfile_continuous _ _) (feeProfile_continuous _ _) ?_ ?_
  · rw [feeProfile_of_pair,feeProfile_of_pair]
    exact displaced_mono s l p r (show j.val ≤ m.val from hjm) i
  · intro x hx
    have hx' : j.val i (x + -offset R h τ k l i) ≠ m.val i (x + -offset R h τ k l i) :=
      fun hu => hx (sub_eq_zero.mp ((feeProfile_sub he hw j m i x).trans (sub_eq_zero.mpr hu)))
    exact ⟨by linarith only [lt_of_not_ge (fun h => hx' (ha _ (.inl h)))],
      by linarith only [lt_of_not_ge (fun h => hx' (ha _ (.inr h)))]⟩

end UniqueCFT.Entropy.Pulse.Variation
end
