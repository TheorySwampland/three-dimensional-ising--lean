module

public import UniqueCFT.Lattice.Report.ReverseFar
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A remote positive test modifies the outer microscopic likelihood.
The complete inner coarse records still enter as common cell factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (likelihood likelihood_positive)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {O J E S : Finset Site}
    {f : (↥J → P.menu.A) → ℝ} {g : (Site → P.menu.A) → ℝ}

namespace Follows

variable (h : W.Follows V hn t) (a : P.menu.A) (x y : Site → P.menu.A)

include h in
theorem outer_cost (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hbox : box m ⊆ O) (hf : Reads (farSide J n m) f) (σ : SpinConfiguration) :
    W.cost hn t V.slot a O x f σ =
      (W.cost hn t V.slot a (O \ box (m+1)) x f σ *
        likelihood V.copies ((O ∩ box (m+1)) \ box m) x σ) * likelihood V.copies (box m) x σ := by
  let T := (P.menu.rule V.slot).update hn t P.menu.mark
  let D := O ∩ box (m+1)
  have hd : D ⊆ O := Finset.inter_subset_left
  have hm : box m ⊆ D := fun i hi => Finset.mem_inter.mpr ⟨hbox hi,
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_succ _))⟩
  have ht : T.Realizes W.copies V.copies := h
  have hu : O \ D = O \ box (m+1) := by
    ext i
    simp [D]
  have he : W.cost hn t V.slot a O x f σ =
      W.cost hn t V.slot a (O \ D) x f σ * likelihood V.copies D x σ := by
    exact ((T.compile J a).split_outer (fun i => (W.copies i.val).kernel σ) x hd
      (far_exterior Finset.inter_subset_right hf)).trans
        (congrArg (_ * ·) (ht.probability_at a ((T.inputs_mono hd).trans ho) x σ))
  rw [he, hu, mul_assoc]
  exact congrArg (_ * ·) (Finset.prod_sdiff hm).symm

theorem pair_cost (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hk : k ≤ m) (hbox : box m ⊆ O)
    (hf : Reads (farSide J n m) f) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hg : Reads S g) (σ : SpinConfiguration) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    W.cost hn t V.slot a O x (fun z => f z * g (Update.fill J a z)) σ =
      W.cost hn t V.slot a O x f σ *
        T.posteriorAt W.copies a (T.inputs (box k)) (box k) x g σ := by
  intro T
  have hb : box k ⊆ O := fun i hi => hbox (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans hk))
  have hb' : box k ⊆ box (m+1) := fun i hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (hk.trans (Nat.le_succ m)))
  have hS : S ⊆ T.inputs (box k) :=
    fun i hi => ((P.menu.rule V.slot).mem_inputs hn t P.menu.mark i (box k)).mpr (hc i hi)
  exact ((T.compile J a).reverse_pair (fun i => (W.copies i.val).kernel σ) x hb
    (far_exterior hb' hf) (Update.compile_reads a J hc hg)).trans
      (congrArg (_ * ·) (T.project W.copies a ((T.inputs_mono hb).trans ho) hS
        (Finset.Subset.refl _) hg x σ))

end Follows
end UniqueCFT.Report.Allowed
end
