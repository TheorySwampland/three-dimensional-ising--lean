module

public import UniqueCFT.Conformal.Pressure.Variation.Price

/-! The price at a replacement word can be read relative to either
original frame. Only endpoint equality, not equality of paths, enters
the transport of the two stationary arms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {R h τ k : ℝ} {u : Frames G.net G.vacuum h τ k}
    {K : Kinematics G} {v : Vacuum G.vacuum} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam u R} {s : Speed R h τ k} {l p q r : Path}

theorem feeProfile_of_pair (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) (i : Bool) :
    feeProfile (pair he hw j).val i = displaced s l p r j.val i := by
  cases i
  · exact (placed he hw j).lower
  · rfl

theorem feeProfile_sub (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j m : Index s p q) (i : Bool) (x : ℝ) :
    feeProfile (pair he hw j).val i x - feeProfile (pair he hw m).val i x =
      j.val i (x + -offset R h τ k l i) - m.val i (x + -offset R h τ k l i) := by
  rw [feeProfile_of_pair,feeProfile_of_pair,displaced,displaced,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,← sub_eq_add_neg x]

theorem SidePrices.on_pair (hd : SidePrices K v c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q)
    (i : Bool) (I : Set ℝ) (hI : IsCompact I)
    (hs : I ⊆ Ioo (offset R h τ k l i) (offset R h τ k (l++p) i)) :
    ∃ B, 0 ≤ B ∧ PatchDensity G ((feeFrame K v V i).map
      (join (Capped.fixed G.net (pair he hw j).val i) (c.station V l p r).both))
        (feeProfile (pair he hw j).val i) I B := by
  rcases j.property with hj|hj
  · exact hd hw hj (pair he hw j).property (placed he hw j) i I hI hs
  · have hw' := other_straight he hw
    let b := (hj.admissible hw').pair
    have hb : Placed s l q r j.val b.val := ⟨rfl,neg_neg _⟩
    have hu : (pair he hw j).val.g = b.val.g := by
      rw [pair_upper,displaced_eq s he,hb.upper]
    have hl : (pair he hw j).val.k = b.val.k := by
      rw [pair_lower,displaced_eq s he,← hb.lower,neg_neg]
    have ht : duration h (l++p++r) = duration h (l++q++r) := by
      rw [duration,duration,Path.endpoint_wrap he l r]
    have hf : Capped.fixed G.net (pair he hw j).val i = Capped.fixed G.net b.val i := by
      simp only [Capped.fixed,Capped.moving,Rails.upper,Rails.lower,hu,hl,ht]
    have hg : feeProfile (pair he hw j).val i = feeProfile b.val i := by
      simp only [feeProfile,hu,hl]
    rw [hf,hg,c.station_eq V he l r]
    have ho : offset R h τ k (l++p) i = offset R h τ k (l++q) i := by
      rw [offset_append,offset_append,offset_eq R h τ k he i]
    rw [ho] at hs
    exact hd hw' hj b.property hb i I hI hs

end UniqueCFT.Entropy.Pulse.Variation
end
