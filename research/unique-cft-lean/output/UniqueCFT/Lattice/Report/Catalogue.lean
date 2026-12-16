module

public import UniqueCFT.Lattice.Report.Padding
public import UniqueCFT.Lattice.Report.MeshCover

/-! A common output alphabet for all fine meshes. The auxiliary
orientation is public, the other inactive coordinates use private coins.
The selected recipe is constant in a neighborhood of every tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Annulus (core zone)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R t T U ε a u : ℝ}

/-- The full exterior is tested against each individual microscopic
posterior, with an intervening annulus as a witness. -/
def RowBound (ν : CriticalState) (p : NormalizationTest) (u T U ε a : ℝ)
    {A : Type} [Fintype A] (F : Sensor A) : Prop :=
  F.Supported ν p a (core u a) ∧ ∃ v ≤ T,
    ∀ i, loss (microscopic ν (core u a)) (microscopic ν (zone v U a))
      (F.rule ν p a (core u a)) (kernel ν (core u a) (zone v U a)) i ≤ ε

theorem RowBound.pad {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (F : ∀ i, Sensor (A i)) (i : I) (h : RowBound ν p u T U ε a (F i)) :
    RowBound ν p u T U ε a (Sensor.pad F i) := by
  obtain ⟨hs, v, hv, hb⟩ := h
  exact ⟨Sensor.pad_supported F i hs, v, hv, fun x =>
    (Sensor.loss_pad F i ν p a _ _ x).trans_le (hb (x i))⟩

/-- A family on a single finite alphabet. Each input radius may be
chosen inside the same prescribed interval. -/
structure Catalogue (ν : CriticalState) (p : NormalizationTest) (r R T U ε : ℝ) where
  I : Type
  [index : Fintype I]
  A : Type
  [finite : Fintype A]
  sensor : I → Sensor A
  radius : I → ℝ
  extent : ∀ i, radius i ∈ Set.Icc r R
  flip : A → A
  involutive : Function.Involutive flip
  symmetric : ∀ i ω b, ((sensor i).read (-ω)).mass (flip b) = ((sensor i).read ω).mass b
  floor : ℝ
  pos : 0 < floor
  regular : ∀ i, (sensor i).Regular (radius i) floor
  tangent : ∀ μ : FieldLaw, NeBot (atField ν p μ) →
    ∃ i, ∀ᶠ a in atField ν p μ, RowBound ν p (radius i) T U ε a (sensor i)
  late : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ i, RowBound ν p (radius i) T U ε a (sensor i)

attribute [instance] Catalogue.index Catalogue.finite

private structure Slot (r R : ℝ) where
  A : Type
  [finite : Fintype A]
  sensor : Sensor A
  radius : ℝ
  extent : radius ∈ Set.Icc r R
  flip : A → A
  involutive : Function.Involutive flip
  symmetric : ∀ ω b, (sensor.read (-ω)).mass (flip b) = (sensor.read ω).mass b
  floor : ℝ
  pos : 0 < floor
  regular : sensor.Regular radius floor

attribute [local instance] Slot.finite

private theorem slots (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (hr : 0 < r) (hR : r < R) (ht : R < t) (hT : t < T) (hU : T ≤ U) (he : 0 < ε)
    [NeBot (atField ν p μ)] :
    ∃ d : Slot r R, ∀ᶠ a in atField ν p μ, RowBound ν p d.radius T U ε a d.sensor := by
  obtain ⟨u, hu, v, hv, A, hA, F, ⟨m, hm, hreg⟩, h⟩ :=
    exists_regular_letter_atField ν p μ hr hR ht hT hU he
  refine ⟨⟨A × Bool, F.oriented, u, hu, fun z => (z.1, !z.2), ?_, ?_, (1/2)*m,
    by positivity, hreg.oriented⟩, ?_⟩
  · rintro ⟨_, b⟩
    simp
  · rintro ω ⟨i,b⟩
    exact F.oriented_flip ω i b
  · exact h.oriented.2.mono fun _ hh => ⟨hh.1, v, hv.2, hh.2⟩

theorem exists_catalogue (ν : CriticalState) (p : NormalizationTest) (hr : 0 < r)
    (hR : r < R) (ht : R < t) (hT : t < T) (hU : T ≤ U) (he : 0 < ε) :
    Nonempty (Catalogue ν p r R T U ε) := by
  obtain ⟨s, hs, he'⟩ := finite_mesh_cover ν p
    (fun (d : Slot r R) a => RowBound ν p d.radius T U ε a d.sensor)
    (fun μ _ => slots ν p μ hr hR ht hT hU he)
  let J := Fin (Fintype.card ↥s)
  let e : J ≃ ↥s := (Fintype.equivFin ↥s).symm
  let d := fun i : J => (e i).val
  let F := fun i : J => (d i).sensor
  let φ := fun x : (∀ i : J, (d i).A) => fun i : J => (d i).flip (x i)
  let m := fun i : J => (d i).floor
  refine ⟨⟨J, (∀ i : J, (d i).A), Sensor.pad F, fun i => (d i).radius,
    fun i => (d i).extent, φ, ?_, ?_, ∏ i, m i, Finset.prod_pos fun i _ => (d i).pos,
    ?_, ?_, ?_⟩⟩
  · intro x
    funext i
    exact (d i).involutive _
  · intro i ω x
    exact Sensor.pad_flip F i (fun j => (d j).flip) (fun j => (d j).symmetric) ω x
  · intro i
    exact Sensor.pad_regular F i (fun j => (d j).pos) (fun j => (d j).regular)
  · intro μ hμ
    obtain ⟨w, hw, hh⟩ := hs μ hμ
    obtain ⟨i, hi⟩ := e.surjective ⟨w,hw⟩
    have heq : d i = w := congrArg Subtype.val hi
    rw [← heq] at hh
    exact ⟨i, hh.mono fun _ ha => RowBound.pad F i ha⟩
  · filter_upwards [he'] with a ha
    obtain ⟨w, hw, hh⟩ := ha
    obtain ⟨i, hi⟩ := e.surjective ⟨w,hw⟩
    have heq : d i = w := congrArg Subtype.val hi
    rw [← heq] at hh
    exact ⟨i, RowBound.pad F i hh⟩

end UniqueCFT.Report
end
