module

public import UniqueCFT.Entropy.Pulse.TailSeam
public import UniqueCFT.Entropy.Pulse.TiltJoin
public import UniqueCFT.Entropy.Pulse.NotchSwap

/-! Repair the upper seam by the planar annular split. The lower seam
is the same identity after exchanging rails. The capped decomposition
is carried through the exchange before reattaching the tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Wedge.System H} {Ω : H} {a L R : ℝ} {i : Rails a L}

theorem upper_seam (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hi : i.Guarded) :
    S.net.alg i.lowerInterior ≤ S.net.alg (i.channel ∪ i.upper) := by
  have hf : ∀ y, y ∉ Icc 0 L → i.g y = 0 :=
    fun y hy => i.g_out y fun hx => hy (Ioo_subset_Icc_self hx)
  have ho : IsOpen i.lowerInterior :=
    (isOpen_opposite _).preimage (continuous_shiftRail _)
  exact hp.upper_of_compact hh hi hf (repair_panel D hp hh hsp hi hf ho
    (fun x _ => panel_below i x)
    (S.net.mono (inter_subset_left.trans subset_union_right)) (S.net.mono subset_union_left))

theorem channel_split (hp : Propagates S.net) (hc : Sweep.CircleCover (planeNet S.net) (a/2))
    (hi : i.Guarded) : S.net.alg i.channel = join (S.net.alg i.capped) (S.net.alg (tails a L)) := by
  rw [← alg_union _ i.open_capped (open_tails _ _)]
  exact le_antisymm (hp.tails_of_circles hc hi)
    (S.net.mono (union_subset inter_subset_left i.tails_inside))

theorem lower_seam (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hc : Sweep.CircleCover (planeNet S.net) (a/2))
    (hJ : Reflection S.net Ω) (u : Motion H)
    (hm : ∀ U, IsOpen U → conjugate u (S.net.alg U) = S.net.alg ((fun p => p+(a,0,a)) '' U))
    (hi : i.Guarded) :
    S.net.alg (region i.g) ≤ S.net.alg (i.channel ∪ i.lower) := by
  have he := (rejoin_upper D _ (upper_seam D hp hh hsp hi.swap)).2
  rw [channel_split hp hc hi.swap] at he
  have ht := congrArg (switched hJ u) he
  have hw : switchRails a '' tails a L = tails a L :=
    Subset.antisymm (image_subset_iff.mpr (fun _ hv => switch_tails hv))
      (fun _ hv => ⟨_,switch_tails hv,switch_twice _ _⟩)
  rw [switched_join,switched_join,switched_commutant,
    switched_alg hJ u hm i.swap.open_capped,switched_alg hJ u hm (open_tails _ _),
    switched_alg hJ u hm i.swap.open_upper,switched_alg hJ u hm i.swap.open_lower,
    i.switch_capped,hw,i.switch_upper,i.switch_lower,← channel_split hp hc hi,
    i.upper_dual D, ← alg_union _ i.open_channel i.open_lower] at ht
  exact ht.symm.le

theorem seams (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hc : Sweep.CircleCover (planeNet S.net) R)
    (hJ : Reflection S.net Ω) (u : Motion H)
    (hm : ∀ U, IsOpen U → conjugate u (S.net.alg U) =
      S.net.alg ((fun p => p+(2*R,0,2*R)) '' U)) : CapSeams S.net (2*R) L := by
  have hc' : Sweep.CircleCover (planeNet S.net) (2*R/2) := by rw [mul_div_cancel_left₀ _ two_ne_zero];exact hc
  exact ⟨fun _ hi => hp.tails_of_circles hc' hi,fun _ hi => upper_seam D hp hh hsp hi,
    fun _ hi => lower_seam D hp hh hsp hc' hJ u hm hi⟩

end UniqueCFT.Entropy.Pulse.Capped
end
