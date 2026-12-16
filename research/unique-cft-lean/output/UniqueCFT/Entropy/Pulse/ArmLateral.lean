module

public import UniqueCFT.Entropy.Pulse.ArmEdge
public import UniqueCFT.Entropy.Pulse.Variation.Outside
public import UniqueCFT.Entropy.Pulse.Reversal.Arc

/-! Parametrize the two unchanged parts of each rail by the travelling
coordinate. An exterior interval of zero length consists of the single
common tip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R L h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {b : Shape}
    {i : Rails (2*R) (duration h (l++p++r))}

def armTrack (s : Speed R h τ k) (w : Path) (j : Bool) : ℝ ≃o ℝ :=
  if j then s.top w else s.bottom w

def armTrace (i : Rails (2*R) L) (j : Bool) (x : ℝ) : Point :=
  (R - (if j then i.g else i.k) x,x,orient j R)

theorem Placed.arm_trace (ha : Placed s l p r b i) (hb : Outward s p b)
    (j : Bool) {t : ℝ} (ht : t ≤ duration h l ∨ duration h (l++p) ≤ t) :
    armTrace i j (armTrack s (l++p++r) j t) =
      sweepPoint R h τ k true (l++p++r) t (orient j R) := by
  let w := l++p++r
  cases j
  · obtain ⟨ε,hε,he⟩ := ha.near_lower hb
    have hx := he (s.bottom w t) (ht.imp
      (fun h => ((s.bottom w).monotone h).trans (le_add_of_nonneg_right hε.le))
      (fun h => (sub_le_self _ hε.le).trans ((s.bottom w).monotone h)))
    have hu := congrArg (railFrame R) (s.edge_lower w t)
    rw [railFrame_twice] at hu
    change (R - i.k (s.bottom w t),s.bottom w t,-R) = sweepPoint R h τ k true w t (-R)
    rw [hx]
    exact (show (R-s.lowerProfile w (s.bottom w t),s.bottom w t,-R) =
      railFrame R (2*R,s.bottom w t,s.lowerProfile w (s.bottom w t)) by
        simp only [railFrame,Prod.mk.injEq,true_and]; ring).trans hu.symm
  · obtain ⟨ε,hε,he⟩ := ha.near_upper hb
    have hx := he (s.top w t) (ht.imp
      (fun h => ((s.top w).monotone h).trans (le_add_of_nonneg_right hε.le))
      (fun h => (sub_le_self _ hε.le).trans ((s.top w).monotone h)))
    have hu := congrArg (railFrame R) (s.edge_upper w t)
    rw [railFrame_twice] at hu
    change (R - i.g (s.top w t),s.top w t,R) = sweepPoint R h τ k true w t R
    rw [hx]
    simp only [railFrame,sub_zero] at hu
    exact hu.symm

theorem Placed.arm_interval (ha : Placed s l p r b i) (hb : Outward s p b)
    (j : Bool) {a d : ℝ} (hd : d ≤ duration h l ∨ duration h (l++p) ≤ a) :
    armTrace i j '' Icc (armTrack s (l++p++r) j a) (armTrack s (l++p++r) j d) =
      (fun t => sweepPoint R h τ k true (l++p++r) t (orient j R)) '' Icc a d := by
  let e := armTrack s (l++p++r) j
  have he : ∀ t ∈ Icc a d, t ≤ duration h l ∨ duration h (l++p) ≤ t :=
    fun _ ht => hd.imp (ht.2.trans ·) (·.trans ht.1)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨t,rfl⟩ := e.surjective y
    have ht : t ∈ Icc a d := ⟨e.le_iff_le.mp hy.1,e.le_iff_le.mp hy.2⟩
    exact ⟨t,ht,(ha.arm_trace hb j (he t ht)).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨e t,⟨e.monotone ht.1,e.monotone ht.2⟩,ha.arm_trace hb j (he t ht)⟩

theorem leftArmPiece_span (s : Speed R h τ k) (l p r : Path)
    (i : Rails (2*R) (duration h (l++p++r))) (j : Bool) :
    (leftArmPiece h τ k l i).span j =
      Icc (armTrack s (l++p++r) j 0) (armTrack s (l++p++r) j (duration h l)) := by
  have hz : armTrack s (l++p++r) j 0 = 0 := by
    cases j
    · exact s.position_before _ (u := -R) (by rw [abs_neg,abs_of_pos s.radius])
        (mul_pos s.shoulder s.step).le
    · exact s.position_before _ (abs_of_pos s.radius).le (mul_pos s.shoulder s.step).le
  have hm : armTrack s (l++p++r) j (duration h l) = offset R h τ k l j := by
    rw [List.append_assoc]
    cases j
    · exact bottom_mark s l (p++r)
    · exact top_mark s l (p++r)
  rw [hz,hm]
  cases j <;> simp [RailPiece.span,leftArmPiece,rim,move,transport,offset,mul_comm]

theorem rightArmPiece_span (s : Speed R h τ k) (l p r : Path)
    (hw : Path.Straight (l++p++r)) (i : Rails (2*R) (duration h (l++p++r))) (j : Bool) :
    (rightArmPiece h τ k (l++p) i).span j =
      Icc (armTrack s (l++p++r) j (duration h (l++p)))
        (armTrack s (l++p++r) j (duration h (l++p++r))) := by
  have hz : armTrack s (l++p++r) j (duration h (l++p++r)) = duration h (l++p++r) := by
    cases j
    · exact s.position_after hw (u := -R) (by rw [abs_neg, abs_of_pos s.radius])
        (sub_le_self _ (mul_pos s.shoulder s.step).le)
    · exact s.position_after hw (abs_of_pos s.radius).le
        (sub_le_self _ (mul_pos s.shoulder s.step).le)
  have hm : armTrack s (l++p++r) j (duration h (l++p)) = offset R h τ k (l++p) j := by
    cases j
    · exact bottom_mark s (l++p) r
    · exact top_mark s (l++p) r
  rw [hz,hm]
  cases j <;> simp [RailPiece.span,rightArmPiece,rim,move,transport,offset,cap,mul_comm]

theorem Placed.left_arm_side (ha : Placed s l p r b i) (hb : Outward s p b) (j : Bool) :
    (leftArmPiece h τ k l i).side j '' (leftArmPiece h τ k l i).span j =
      (fun t => sweepPoint R h τ k true (l++p++r) t (orient j R)) '' Icc 0 (duration h l) := by
  rw [leftArmPiece_span s]
  exact ha.arm_interval hb j (Or.inl le_rfl)

theorem Placed.right_arm_side (ha : Placed s l p r b i) (hb : Outward s p b)
    (hw : Path.Straight (l++p++r)) (j : Bool) :
    (rightArmPiece h τ k (l++p) i).side j '' (rightArmPiece h τ k (l++p) i).span j =
      (fun t => sweepPoint R h τ k true (l++p++r) t (orient j R)) ''
        Icc (duration h (l++p)) (duration h (l++p++r)) := by
  rw [rightArmPiece_span s _ _ _ hw]
  exact ha.arm_interval hb j (Or.inr le_rfl)

end UniqueCFT.Entropy.Pulse.Variation
end
