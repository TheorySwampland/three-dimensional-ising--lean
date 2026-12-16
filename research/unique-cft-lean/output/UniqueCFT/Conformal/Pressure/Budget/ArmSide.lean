module

public import UniqueCFT.Conformal.Pressure.Budget.Arm
public import UniqueCFT.Conformal.Pressure.LowerRoom
public import UniqueCFT.Conformal.Pressure.Side

/-! Test a marked step against the opposite rail, both fixed tails
and both exterior arms. Reflection and one vertical displacement
transport the same construction to the lower step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L R x : ℝ} {i : Rails a L} {U : Set Point}

private theorem switch_region (hi : U ⊆ i.channel) :
    switchRails a '' U ⊆ region i.swap.g := by
  rintro _ ⟨q,hq,rfl⟩
  have hg : i.swap.g = const a + -i.k := by
    funext y
    exact sub_eq_add_neg _ _
  rw [hg,← vertical_image]
  exact ⟨reflect (shiftRail a q),(hi hq).2,by
    simp [reflect,shiftRail,nullMove,switchRails,sub_eq_add_neg,add_comm]⟩

private theorem switch_closed (hc : IsCompact (closure U)) :
    closure (switchRails a '' U) = switchRails a '' closure U :=
  Subset.antisymm
    (closure_minimal (image_mono subset_closure) (hc.image (switch_continuous a)).isClosed)
    (image_closure_subset_closure_image (switch_continuous a))

theorem LocalTest.upper_arm (d : LocalTest G a) (hg : i.Guarded) (hx : x ∈ Ioo 0 L)
    (ho : IsOpen U) (ht : CompactTests G.net ((i.lower ∪ tails a L) ∪ U))
    (hi : U ⊆ i.channel) (hc : IsCompact (closure U))
    (hs : ∀ q ∈ closure U, spacelike q (0,x,i.g x)) :
    LocalRoom G (join (join (G.net.alg i.lower) (G.net.alg (tails a L))) (G.net.alg U))
      i.g x := by
  have h := d.arm hg hx ho ht (hi.trans inter_subset_left) hc hs
  rwa [alg_union _ (i.open_lower.union (open_tails _ _)) ho,
    alg_union _ i.open_lower (open_tails _ _)] at h

theorem LocalTest.lower_arm (d : LocalTest G a) (D : CutData K.system)
    (V : RailMotion G.net G.vacuum R) (hΩ : ‖G.vacuum‖ = 1)
    (hg : i.Guarded) (hx : x ∈ Ioo 0 L) (ho : IsOpen U)
    (ht : CompactTests G.net ((i.swap.lower ∪ tails a L) ∪ switchRails a '' U))
    (hi : U ⊆ i.channel) (hc : IsCompact (closure U))
    (hs : ∀ q ∈ closure U, spacelike q (a,x,i.k x)) :
    LocalRoom G ((FeeFrame.lower K V hΩ a).map
      (join (join (G.net.alg i.upper) (G.net.alg (tails a L))) (G.net.alg U))) (-i.k) x := by
  have hc' : IsCompact (closure (switchRails a '' U)) := by
    rw [switch_closed hc]
    exact hc.image (switch_continuous a)
  have hs' : ∀ q ∈ closure (switchRails a '' U), spacelike q (0,x,i.swap.g x) := by
    rw [switch_closed hc]
    rintro _ ⟨q,hq,rfl⟩
    have h := (switch_spacelike a _ _).mpr (hs q hq)
    simpa only [switchRails,sub_self,Rails.swap_g,Layer.lower] using h
  have h := (d.arm hg.swap hx (switch_open a ho) ht (switch_region hi) hc' hs').vertical K hΩ (-a)
  have he : const (-a) + i.swap.g = -i.k := by
    funext y
    change -a + (a - i.k y) = -i.k y
    rw [sub_eq_add_neg,neg_add_cancel_left]
  rw [he,alg_union _ (i.swap.open_lower.union (open_tails _ _)) (switch_open _ ho),
    alg_union _ i.swap.open_lower (open_tails _ _),conjugate_join,
    ← lowerTest_join D i,← lowerTest_alg D a ho] at h
  simp only [FeeFrame.lower]
  rw [← alg_union _ i.open_upper (open_tails _ _),
    ← alg_union _ (i.open_upper.union (open_tails _ _)) ho,turn_on_open D V _
      ((i.open_upper.union (open_tails _ _)).union ho),
    alg_union _ (i.open_upper.union (open_tails _ _)) ho,
    alg_union _ i.open_upper (open_tails _ _),conjugate_join,Conjugation.image_join]
  exact h

end UniqueCFT.Entropy.Pressure.Budget
end
