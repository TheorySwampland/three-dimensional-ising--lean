module

public import UniqueCFT.Entropy.Pulse.Mount

/-!
# Reading a physical segment in its stationary frame

The terminal motion is used only on the local algebras. Thus endpoint
equality suffices, even if the chosen unitaries carry different phases.
The finiteness input consists solely of the actual cut costs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.DiskSeam

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ} {u : Frames N Ω h τ k}
    (d : DiskSeam u R) (V : RailMotion N Ω R) {p q : Path}

private theorem station_ext {s t : Station Ω}
    (hl : s.left = t.left) (hr : s.right = t.right)
    (hs : s.start = t.start) (hf : s.finish = t.finish) : s = t := by
  cases s
  cases t
  simp only at hl hr hs hf
  cases hl
  cases hr
  cases hs
  cases hf
  rfl

theorem station_eq (he : Path.endpoint p = Path.endpoint q) (l r : Path) :
    d.station V l p r = d.station V l q r := by
  apply station_ext
  · rfl
  · simp only [station, transport_eq_of_endpoint h τ k he]
  · rfl
  · simp only [station, transport_eq_of_endpoint h τ k he]

theorem apart (l p r : Path) : Apart (segment N R h τ k l p) (d.station V l p r).both := by
  rw [V.segment_eq u]
  simp only [Station.both, station]
  rw [V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
    V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _), ← conjugate_join]
  have e : conjugate (u.op p) (N.alg (pathArm R h τ k true r)) ≤
      N.alg (pathArm R h τ k true (p++r)) := by
    rw [d.cuts.right_join]; exact le_join_right _ _
  exact ((d.cuts.ld l).symm.join_left (d.cuts.lr l p).symm |>.join_right
    (((d.cuts.dr (p++r)).mono le_rfl e).join_left (d.cuts.rr p r))).conjugate _

theorem external_eq (v : Vacuum Ω) (l p r : Path) :
    let a := d.station V l p r
    external Ω a.left a.start a.finish a.right (segment N R h τ k l p) =
      full N Ω R h τ k l p + full N Ω R h τ k (l++p) r := by
  simp only [station]
  rw [V.segment_eq u, V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
    V.placed_eq u _ (isOpen_disk _), V.placed_move_eq u _ _ (isOpen_disk _),
    V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _),
    external_fixed _ v.unit (fixes V u l)]
  exact (d.cuts.external_eq v l p r).symm

variable [TopologicalSpace.SeparableSpace H] {ι : Type*} [Preorder ι] {f : RailFamily Ω ι}

include d V in
theorem located (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hf : ∀ l r, full N Ω R h τ k l r ≠ ⊤)
    {a : Station Ω} (x : a.Rejoins f) {l p r : Path} {i : ι}
    (he : a = d.station V l p r) (ho : (wholeTube N R h τ k (l++p++r)).commutant = f.outer i) :
    Located (x.placement v) (fun w => N.alg (pathArm R h τ k false w)) (N.alg (Geometry.Pulse.disk R))
      (fun w => N.alg (pathArm R h τ k true w)) u.op l p r i (V.op * u.op l) := by
  subst a
  refine ⟨fixes V u l, V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
    V.placed_eq u _ (isOpen_disk _), V.placed_move_eq u _ _ (isOpen_disk _),
    V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _), ?_⟩
  rw [← V.segment_eq u]
  apply x.segment_eq v hr (d.apart V l p r) (le_join_left _ _) (V.finish_le u hg l p)
  · rw [d.external_eq V v l p r]
    exact ENNReal.add_ne_top.mpr ⟨hf _ _,hf _ _⟩
  · exact (V.segment_cap u hg l p r).trans ho

end UniqueCFT.Entropy.Pulse.DiskSeam
end
