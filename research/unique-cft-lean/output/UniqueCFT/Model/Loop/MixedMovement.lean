module

public import UniqueCFT.Model.Loop.MixedSeries
public import UniqueCFT.Lattice.Planar.Mixed.Cover
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

/-! From local mixed comparisons to exactness on the original free
interface. First the finitely many special points are moved, then the
compact remainder. The final displacement equals a constant throughout
the moving layer, so a nonexceptional endpoint is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Planar.PlanePartition Spectrum Set Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V : Set ℂ} {F : Finset ℂ}

def PatchMove (U W V : Set ℂ) (c d : Cutoff) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0,
    PlanePartition (grow U V (c.width t)) W (rest U V (c.width t)) →
    LocalPatch hμ hR (grow U V (c.width t)) W
      (rest U V (c.width t) ∩ grow U V (d.width t))

theorem mixed_movement (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : Conical U V)
    {c : Cutoff} (hp : Cutoff.Path (PatchMove hμ hR U W V) c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, mixed hμ hR (grow U V (c.width t)) W =
      (mixed hμ hR (rest U V (c.width t)) W).commutant →
      mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  unfold Cutoff.Path at hp
  induction hp with
  | refl =>
    exact .of_forall fun t hh => by
      rw [Cutoff.width_zero,grow_zero,h.rest_zero hn] at hh
      exact hh
  | @tail b c _ hbc ih =>
    obtain ⟨hl,hm⟩ := hbc
    filter_upwards [ih,hm,b.partition h hn hb hi,c.partition h hn hb hi,self_mem_nhdsWithin]
      with t ht ht' hp hq hpos hd
    have hw := Cutoff.width_mono hl (show 0 < t from hpos).le
    exact ht (mixed_patch hμ hR hp hq (grow_mono _ _ hw) (rest_anti _ _ hw) (ht' hp) hd)

theorem mixed_constant_layer (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, mixed hμ hR (grow U V (fun _ => t)) W =
      (mixed hμ hR (rest U V (fun _ => t)) W).commutant →
      mixed hμ hR U W = (mixed hμ hR V W).commutant) :
    mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  obtain ⟨b,hb',hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  change 0 < b at hb'
  let L := fun t : ℝ => grow U V (fun _ => t)
  let J := fun t : ℝ => rest U V (fun _ => t)
  have hl : b/4 < b/2 := by linarith only [hb']
  have hd : Icc (b/4) (b/2) ⊆ Ioo 0 b :=
    fun _ ht => ⟨by linarith only [ht.1,hb'],by linarith only [ht.2,hb']⟩
  have hc := countable_mixed_exception hμ hR (U := L) (W := fun _ => W) (V := J) hl
    (fun _ ht => h.distance hn hb (hd ht).1)
    (fun _ ht _ _ hst => distance_buffer U V hn hb (hd ht).1.le hst)
  by_contra he
  apply hl.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply hc.mono
  intro t ht
  exact ⟨ht,fun hu => he (hs (hd (Ioo_subset_Icc_self ht)) hu.symm)⟩

theorem mixed_of_local_patches (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : Conical U V)
    (hf : ∀ q ∈ F, Cutoff.First (PatchMove hμ hR U W V) q)
    (ho : ∀ q ∈ closure U ∩ closure V, q ∉ F →
      Cutoff.Ordinary (PatchMove hμ hR U W V) q) :
    mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  obtain ⟨c,hc,hs⟩ := Cutoff.cover (interface_compact hb) hf ho
  apply mixed_constant_layer hμ hR h hn hb
  filter_upwards [mixed_movement hμ hR h hn hb hi hc,thin_covered hn hb
    (show IsOpen c.plateau from isOpen_interior) hs,self_mem_nhdsWithin] with t ht hv hp
  obtain ⟨hl,hr⟩ := same_on_thin (show 0 < t from hp) (fun z => (c.range z).2)
    (fun z hz he => interior_subset (hv z hz he))
  unfold Cutoff.width at ht
  rw [hl,hr] at ht
  exact ht

end UniqueCFT.GNS
end
