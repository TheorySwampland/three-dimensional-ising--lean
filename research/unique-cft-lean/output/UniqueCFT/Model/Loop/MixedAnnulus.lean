module

public import UniqueCFT.Model.Loop.Puncture
public import UniqueCFT.Model.Loop.MeasuredPatch
public import UniqueCFT.Conformal.Collar.Exterior
public import UniqueCFT.Lattice.Curve.Window

/-! Truncating an exact mixed exterior. An exact annulus lies inside
the truncated quantum part. Enlarging this annulus costs at most
the information between two separated disks and their exteriors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep PulseWord.Algebra Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A D B P : Set ℂ}

theorem annulus_outside (hd : Curve.Region D) (hi : closure A ⊆ D) :
    join (planeNet (completedGround hμ hR).net (D \ closure A))
      (planeNet (completedGround hμ hR).net (closure D)ᶜ) =
      planeNet (completedGround hμ hR).net (closure A)ᶜ := by
  symm
  apply curve_join hμ hR isClosed_closure.isOpen_compl (hd.isOpen.sdiff isClosed_closure)
    isClosed_closure.isOpen_compl (fun _ hx => hx.2)
    (compl_subset_compl.mpr (hi.trans subset_closure))
  exact hd.curve.mono fun _ hx => ⟨by_contra fun h => hx.2 (.inr h),
    fun h => hx.2 (.inl ⟨interior_subset h,hx.1⟩)⟩

theorem mixed_annulus (ha : Curve.Region A) (hd : Curve.Region D)
    (hb : Curve.Region B) (hp : Curve.Region P)
    (hbp : Disjoint B P) (hn : A.Nonempty) (hi : closure A ⊆ D) (hj : closure (B ∪ P) ⊆ A)
    (ea : Curve.Exact (planeNet (completedGround hμ hR).net) A)
    (er : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure A))
    (eb : Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) B P) :
    Curve.MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (D \ closure (B ∪ P)) P := by
  let M := planeNet (completedGround hμ hR).net
  let U := D \ closure (B ∪ P)
  let O := (closure D)ᶜ
  let Z := D \ closure A
  have hm := completed_local hμ hR
  have v := vacuum_information R
  have haD := subset_closure.trans hi
  have hz : Z.Nonempty := by
    by_contra h
    have he : D = closure A := Subset.antisymm
      (fun x hx => by_contra fun hk => h ⟨x,hx,hk⟩) hi
    have ht : IsClopen D := ⟨he.symm ▸ isClosed_closure,hd.isOpen⟩
    exact ha.bounded.isCompact_closure.ne_univ (he.symm.trans (ht.eq_univ (hn.mono haD)))
  have ho : IsOpen O := isClosed_closure.isOpen_compl
  have hne : O.Nonempty := nonempty_compl.mpr hd.bounded.isCompact_closure.ne_univ
  have hdo : Disjoint D O :=
    disjoint_left.mpr fun _ hx he => he (subset_closure hx)
  have hno : closure O ≠ univ := by
    have hs : closure O ⊆ Dᶜ := closure_minimal (disjoint_left.mp hdo.symm) hd.isOpen.isClosed_compl
    intro he
    obtain ⟨x,hx⟩ := hn.mono haD
    exact hs (he.symm ▸ mem_univ x) hx
  have hx := Curve.exterior_test (completedGround hμ hR) hm ho hno
  have h₁ : Cyclic (M Z) (vacuum R) :=
    Notch.plane_cyclic (completedGround hμ hR) _ (hd.isOpen.sdiff isClosed_closure) hz
  have h₂ : Cyclic (M O) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ ho hne
  have h₃ : M Z ≤ mixed hμ hR U P :=
    (hm.isotone (sdiff_subset_sdiff_right (hj.trans subset_closure))).trans (le_join_left _ _)
  have h₄ : Apart (M A) (M O) := hm.locality (hdo.mono_left haD)
  have h₅ : M Z = cap (M A) (M O) := by
    unfold M O Z
    rw [cap,join_comm,← puncture_outside hμ hR ha.isOpen ha.curve]
    exact (er.eq hm).symm
  have h₆ : join (M Z) (M O) = (M A).commutant := by
    exact (annulus_outside hμ hR hd hi).trans
      (by unfold M; rw [← ea.eq hm,VonNeumannAlgebra.commutant_commutant])
  have hBP : B ∪ P ⊆ A := subset_closure.trans hj
  have hPD : P ⊆ D := (subset_union_right.trans hBP).trans haD
  have hq : Apart (mixed hμ hR U P) (M O) :=
    (hm.locality (hdo.mono_left sdiff_subset)).join_left
      ((hm.locality (hdo.mono_left hPD)).mono (diagonal_le hμ hR hp.isOpen hp.curve) le_rfl)
  have h₇ : join (mixed hμ hR U P) (M O) = (mixed hμ hR B P).commutant := by
    rw [measured_exact hμ hR hb.isOpen hp.isOpen hb.curve hp.curve hbp eb,
      VonNeumannAlgebra.commutant_commutant,mixed,mixed,join_assoc,join_comm (diagonal hμ hR P),
      ← join_assoc]
    exact congrArg (fun a => join a (diagonal hμ hR P))
      (annulus_outside hμ hR hd (hj.trans haD))
  have hle : mixed hμ hR B P ≤ M A := PulseWord.Algebra.join_le.mpr
    ⟨hm.isotone (subset_union_left.trans hBP),
      (diagonal_le hμ hR hp.isOpen hp.curve).trans (hm.isotone (subset_union_right.trans hBP))⟩
  have hf := ((completed_exterior_finite hμ hR A D ha.isOpen ha.bounded hd.isOpen (hn.mono haD)
    hi).mono v.unit le_rfl (hm.locality hdo.symm)).swap v.unit h₄
  have hf' : chargeAt (vacuum R) (mixed hμ hR B P) (M A) (M O) ≠ ⊤ := by
    rw [hf.charge_inclusion v.unit v.recovery (spatial_approximable hx) hle h₄]
    exact ENNReal.ofReal_ne_top
  have hh := spatial_expand v.unit h₃ hq h₁ h₂ hx h₄ h₅ h₆ h₇ hf'
  change (mixed hμ hR (closure (U ∪ P))ᶜ P).commutant ≤ mixed hμ hR U P
  rw [hh,cap]
  have inh (Y : Set ℂ) (hy : IsOpen Y) (hy' : Disjoint Y (U ∪ P)) :
      Y ⊆ (closure (U ∪ P))ᶜ := by
    have ht : closure (U ∪ P) ⊆ Yᶜ :=
      closure_minimal (disjoint_left.mp hy'.symm) hy.isClosed_compl
    exact fun _ h₁ h₂ => ht h₂ h₁
  have ib := inh B hb.isOpen (disjoint_union_right.mpr
    ⟨disjoint_left.mpr (fun _ h h' => h'.2 (subset_closure (.inl h))),hbp⟩)
  have io := inh O ho (hdo.symm.mono_right (union_subset sdiff_subset hPD))
  exact anti (PulseWord.Algebra.join_le.mpr ⟨mixed_le_mixed hμ hR ib Subset.rfl,
    (hm.isotone io).trans (le_join_left _ _)⟩)

end UniqueCFT.GNS
end
