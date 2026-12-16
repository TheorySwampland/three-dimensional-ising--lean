module

public import UniqueCFT.Entropy.Pulse.Variation.Divide
public import UniqueCFT.Entropy.Pulse.Variation.Rejoin
public import UniqueCFT.Geometry.Pulse.RailPieceTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The displaced middle includes the original segment and stays
inside the full capped region. Its algebra can therefore be used at
both end disks of every intermediate shape. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open Sweep (CircleCover)

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}

theorem middle_side (s : Speed R h τ k) (p : Path) (j : Bool) (a : ℝ) :
    (middlePiece R h τ k p (curve s p)).side j (axis s p j a) =
      sweepPoint R h τ k true p a (orient j R) := by
  simp only [RailPiece.side,middlePiece,curve_axis,orient_twice]
  rw [axis_apply]
  have hw : width R (orient j R) = 0 := by cases j <;> simp
  simp only [sweepPoint,Geometry.Pulse.cap,orient_true,hw,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem original_border (s : Speed R h τ k) (p : Path) :
    (middlePiece R h τ k p (curve s p)).border ⊆ outwardEdge R h τ k true p := by
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|he)
  · exact Or.inl (Or.inl (mem_image_of_mem _ hu))
  · exact Or.inl (Or.inr ⟨u,hu,s.sweep_finish true p u⟩)
  obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp he
  rw [middle_span] at hx
  obtain ⟨a,rfl⟩ := (axis s p j).surjective x
  rw [middle_side]
  exact Or.inr ⟨(orient j R,a), ⟨by cases j <;> simp, (axis_mem s p j).mp hx⟩,rfl⟩

theorem Outward.tube_le (hf : Outward s p f) :
    outwardTube R h τ k true p ⊆ (middlePiece R h τ k p f).body := by
  refine Subset.trans ?_ (middle_anti _ _ _ _ hf.le)
  intro x hx
  have hu := tubeMargin_pos.mp hx.1
  rw [(trajectory_end k p s.step s.shoulder s.short).1] at hu
  exact ⟨middle_margin.mpr hu,fun _ hz => hx.2 _ (original_border s p hz)⟩

def piece (N : Net H) (R h τ k : ℝ) (l p : Path) (f : Shape) :=
  placed N R h τ k l (middlePiece R h τ k p f).body

theorem Outward.segment_le (hf : Outward s p f) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (V : RailMotion N Ω R) (u : Frames N Ω h τ k)
    (l : Path) : segment N R h τ k l p ≤ piece N R h τ k l p f := by
  rw [V.segment_eq u,piece,V.placed_eq u _ (middle_regular _ _ _ _ hf.lip).open_body]
  apply conjugate_mono
  have hle := N.mono hf.tube_le
  rw [s.tube_join hp hc] at hle
  exact hle

theorem start_advance (s : Speed R h τ k) (l : Path) {x : ℝ} (hx : |x| < R) :
    0 ≤ duration h l + endBend h τ k l * x := by
  have hm := (s.position l hx.le).monotone (duration_nonneg s.step.le l)
  rw [s.position_before l hx.le (mul_pos s.shoulder s.step).le, s.position_apply,
    (trajectory_end k l s.step s.shoulder s.short).1,mul_comm x] at hm
  exact hm

theorem ambient_whole_margin (s : Speed R h τ k) (hw : Path.Straight (l++p++r))
    {z : ℝ × ℝ} (hz : 0 < (ambient R h τ k l p f).margin z) :
    0 < (wholePiece i).margin z := by
  obtain ⟨hu,hl,hr⟩ := ambient_margin.mp hz
  have hb : endBend h τ k (l++p) + endBend h τ k r = 0 := by
    rw [← endBend_append]
    obtain ⟨n,hn⟩ := hw
    rw [endBend,hn]
    simp [Path.coords,Path.horizontal]
  rw [wholePiece_margin,duration_append]
  exact ⟨hu,by linarith only [hl,start_advance s l hu],
    by linarith only [hr,start_advance s r hu,congrArg (· * z.2) hb]⟩

namespace StationGraph

variable (hF : StationGraph s l p r i F)
include hF

theorem whole_capped : railFrame R '' (wholePiece i).body ⊆ i.capped := by
  refine i.subset_capped (isOpen_railFrame _ (wholePiece_regular i).open_body)
    (hF.within_channel (wholePiece_regular i) hF.whole_border) ?_
  rintro _ ⟨z,hz,rfl⟩ _ ht
  obtain ⟨hu,hl,hr⟩ := (wholePiece_margin i).mp hz.1
  exact railFrame_spacelike_tails hu hl hr
    (fun _ hv => hz.2 _ (Or.inl (Or.inl (mem_image_of_mem _ hv))))
    (fun _ hv => hz.2 _ (Or.inl (Or.inr (mem_image_of_mem _ hv)))) ht

theorem whole_eq : railFrame R '' (wholePiece i).body = i.capped := by
  refine Subset.antisymm hF.whole_capped ?_
  intro z hz
  exact ⟨railFrame R z,capped_wholePiece s.radius i (mem_image_of_mem _ hz),railFrame_twice _ _⟩

theorem inside (hp : Propagates N) (V : RailMotion N Ω R)
    (hw : Path.Straight (l++p++r)) (ha : Placed s l p r f i) (hf : Outward s p f) :
    piece N R h τ k l p f ≤ N.alg i.capped := by
  have hm := ambient_regular (R := R) h τ k l p hf.lip
  have hw' := wholePiece_regular i
  rw [piece,placed,place_body,← hF.whole_eq,← V.image _ hm.open_body,
    ← V.image _ hw'.open_body]
  apply conjugate_mono
  exact hp F _ _ hm.open_body hw'.open_body fun _ hx _ hy hn =>
    hw'.graph_mem hF.whole_border hy (ambient_whole_margin s hw
      (hm.causal (hF.ambient_border ha) hx hy hn))

end StationGraph
end UniqueCFT.Entropy.Pulse.Variation
end
