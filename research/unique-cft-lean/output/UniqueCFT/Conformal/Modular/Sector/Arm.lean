module

public import UniqueCFT.Conformal.Modular.Sector.Matrix
public import UniqueCFT.Conformal.Modular.Sector.Pair
public import UniqueCFT.Entropy.Pulse.Moving
public import UniqueCFT.Entropy.Pulse.DiskReserve
public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.WordIntrinsic
public import UniqueCFT.Geometry.Sector.Reserve

/-! The arm comparison for independent changes of the two half-disks.
The spatial half-turn reverses the two signs, hence the conditional
gain is exchanged before enlarging each test to its complete arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.Pulse UniqueCFT.Modular.Inclusion
open Entropy.PulseWord.Algebra Entropy.Pulse Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω : H} {U V M : VonNeumannAlgebra H} {R L s r : ℝ}
    {F : Profile} {k : ℕ → ℝ} {u : Motion H}

def diskInterior (G : Ground H) (hR : 0 < R) (d : CompactTests G.net (disk R)) :
    Interior G.vacuum (G.net.alg (disk R)) := by
  refine d.toInterior G.locality G.cyclic (isOpen_disk _) (disk_exterior G.locality G.cyclic hR) ?_
  intro K hK hV
  have hu := isOpen_spacelike_family hK (continuous_id (X := Point))
  obtain ⟨x,hx,hxV⟩ := mem_closure_iff.mp (disk_rim hR) _ hu
    (fun y hy => reverse_spacelike ((mem_disk_iff.mp (hV hy)).2.2 true 0
      ⟨neg_nonpos.mpr hR.le,hR.le⟩))
  exact ⟨x,hxV,fun y hy => reverse_spacelike (hx y hy)⟩

/-- A pair of subalgebras of the two actual swept arms. The left
change of angular profile corresponds to the positive transverse arm. -/
structure ArmPair (G : Ground H) (R L s : ℝ) (U V : VonNeumannAlgebra H) : Prop where
  speed : |s| * R < 1
  left : U ≤ G.net.alg (constantArm R L s true)
  right : V ≤ G.net.alg (constantArm R L s false)
  approxLeft : Approximable U
  approxRight : Approximable V

namespace ArmPair

variable (a : ArmPair G R L s U V)
include a

theorem outside (hR : 0 < R) (hL : 0 ≤ L) :
    G.net.alg (reserve R L) ≤ (join (join (G.net.alg (disk R)) U) V).commutant := by
  have hd : Apart (G.net.alg (reserve R L)) (G.net.alg (disk R)) :=
    G.locality _ _ (isOpen_disk _) (reserve_open _ _) fun _ hp _ hy => reserve_disk hR hL hp hy
  have ha (i : Bool) : Apart (G.net.alg (reserve R L)) (G.net.alg (constantArm R L s i)) :=
    G.locality _ _ (isOpen_arm _ _ _ _ _) (reserve_open _ _)
      fun _ hp _ hy => reserve_arm hR hL a.speed hp hy
  exact (hd.join_right ((ha true).mono le_rfl a.left)).join_right ((ha false).mono le_rfl a.right)

theorem apart : Apart (join (G.net.alg (disk R)) V) U :=
  (separate G.net G.locality R L (fun x => s*x) (fun x => s*x^2)).mono
    (join_mono le_rfl a.right) a.left

theorem right_disk : Apart (G.net.alg (disk R)) V := by
  have hd : Apart (G.net.alg (disk R)) (G.net.alg (constantArm R L s false)) :=
    G.locality _ _ (isOpen_arm _ _ _ _ _) (isOpen_disk _)
      fun _ hp _ hy => spacelike_disk hp hy
  exact hd.mono le_rfl a.right

theorem left_disk : Apart (G.net.alg (disk R)) U :=
  a.apart.mono (le_join_left _ _) le_rfl

theorem disjoint : Apart U V := (a.apart.mono (le_join_right _ _) le_rfl).symm

theorem charge (v : Vacuum G.vacuum) :
    chargeAt G.vacuum (G.net.alg (disk R)) (join (G.net.alg (disk R)) U) V ≤
      info G.net G.vacuum R L (fun x => s*x) (fun x => s*x^2) := by
  have hs := FiniteChain.symmetric v.finite v.unit (adjoins G.vacuum)
    a.approxLeft a.approxRight a.left_disk.symm a.disjoint a.right_disk
  refine hs.le.trans ?_
  have h := separate G.net G.locality R L (fun x => s*x) (fun x => s*x^2)
  exact (chargeAt_mono _ _ _ a.left).trans (chargeAt_le_of_interval v.unit le_rfl
    (join_mono le_rfl a.right) (h.mono (le_join_left _ _) le_rfl) h)

def frame [TopologicalSpace.SeparableSpace H] (v : Vacuum G.vacuum)
    (hR : 0 < R) (hL : 0 ≤ L) (d : CompactTests G.net (disk R)) :
    Table.Frame G.vacuum (G.net.alg (disk R)) (join (G.net.alg (disk R)) U) V := by
  letI : Nontrivial H := ⟨G.vacuum,0,by
    intro he
    have h := v.unit
    simp [he] at h⟩
  have hd : Approximable (G.net.alg (disk R)) := ⟨_,d.matrices⟩
  exact ⟨le_join_left _ _, a.right_disk.join_left a.disjoint, diskInterior G hR d,
    hd.join_of_apart a.approxLeft a.left_disk, a.approxRight,
    Cyclic.mono (G.cyclic _ (reserve_open _ _) (reserve_nonempty hR L)) (a.outside hR hL)⟩

end ArmPair

theorem Converges.pull {A : ℕ → VonNeumannAlgebra H}
    (h : Converges Ω (fun j => conjugate u (A j)) M) (hu : u Ω = Ω) :
    Converges Ω A (conjugate u⁻¹ M) := by
  have hi : u⁻¹ Ω = Ω := u.injective ((u.apply_symm_apply _).trans hu.symm)
  intro t ht
  have hl : StrongLimit (fun _ : ℕ => u⁻¹) atTop u⁻¹ := fun _ => tendsto_const_nhds
  have he (N : VonNeumannAlgebra H) : boostAt Ω (conjugate u⁻¹ N) t =
      u⁻¹ * boostAt Ω N t * (u⁻¹)⁻¹ := (canonical Ω).covariant N u⁻¹ hi t ht
  have hh := (hl.mul (h t ht)).mul hl.inv
  simp only [← he, conjugate_inv] at hh
  exact hh

variable [TopologicalSpace.SeparableSpace H]

/-- The four limits are taken after a single vacuum-preserving motion.
The entropy estimate and the common test regions remain in the original
frame, where the two measured arms have fixed length. -/
theorem opening_of_arms {A B : ℕ → VonNeumannAlgebra H}
    (v : Vacuum G.vacuum) (hR : 0 < R) (hL : 0 ≤ L) (d : CompactTests G.net (disk R))
    (hu : u G.vacuum = G.vacuum)
    (hp : ∀ j, ArmPair G R L (k j) (A j) (B j))
    (hg : Tendsto (fun j => info G.net G.vacuum R L (fun x => k j*x) (fun x => k j*x^2))
      atTop (𝓝 0))
    (ha : Converges G.vacuum
      (fun j => conjugate u (join (join (G.net.alg (disk R)) (A j)) (B j)))
      (G.net.alg (sector ((2*R)⁻¹ • F) (2*R))))
    (hb : Converges G.vacuum (fun j => conjugate u (join (G.net.alg (disk R)) (B j)))
      (G.net.alg (sector ((2*R)⁻¹ • pair unitRoof F) (2*R))))
    (hc : Converges G.vacuum (fun j => conjugate u (join (G.net.alg (disk R)) (A j)))
      (G.net.alg (sector ((2*R)⁻¹ • pair F unitRoof) (2*R))))
    (hd : Converges G.vacuum (fun _ : ℕ => conjugate u (G.net.alg (disk R)))
      (G.net.alg (sector ((2*R)⁻¹ • unitRoof) (2*R))))
    (hr : 0 < r) : opening G R F r := by
  have h := converging_ratio v (fun j => (hp j).frame v hR hL d)
    (G.cyclic _ (isOpen_disk _) (disk_nonempty hR))
    (G.cyclic _ (reserve_open R L) (reserve_nonempty hR L))
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun j => (hp j).outside hR hL)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => bot_le) (fun j => (hp j).charge v))
    (ha.pull hu) (hb.pull hu) (hc.pull hu) (hd.pull hu) hr
  have hi : u⁻¹ G.vacuum = G.vacuum := u.injective ((u.apply_symm_apply _).trans hu.symm)
  have he (N : VonNeumannAlgebra H) : boostAt G.vacuum (conjugate u⁻¹ N) r =
      u⁻¹ * boostAt G.vacuum N r * (u⁻¹)⁻¹ := (canonical G.vacuum).covariant N u⁻¹ hi r hr
  simp only [he, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
  unfold opening Identity
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, mul_inv_rev] using
    congrArg (fun x => u * x * u⁻¹) h

end UniqueCFT.Modular.Sector
end
