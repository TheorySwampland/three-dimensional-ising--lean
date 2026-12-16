module

public import UniqueCFT.Lattice.Report.ReverseArrayShift
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Abel

/-! A coarse displacement moves each fine block by the block size
times that displacement. The exact finite Bayes formula therefore
translates both the output record and the input observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open scoped Classical

variable {n : ℕ} {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}

theorem Response.Block.owner_shift (hn : 0 < n) (j d : Site) :
    owner n (j + n • d) = owner n j + d := by
  apply owner_eq hn
  have h := owner_mem hn j
  rw [translated_cell,mem_translate] at h
  rw [translated_cell,mem_translate,smul_add,
    show j + n • d - (n • owner n j + n • d) = j - n • owner n j by abel]
  exact h

namespace Formula

variable (F : Formula φ r m) (hn : 0 < n) (t : ℝ) (H : A → ℝ)

theorem inputs_shift (O : Finset Site) (d j : Site) :
    j + n • d ∈ (F.update hn t H).inputs (O.image (· + d)) ↔
      j ∈ (F.update hn t H).inputs O := by
  rw [mem_inputs,mem_inputs,owner_shift hn]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rwa [← add_right_cancel he]
  · exact fun h => Finset.mem_image_of_mem _ h

theorem update_shift (d j : Site) (z : Site → A) :
    (F.update hn t H).rule (j+d) z =
      (F.update hn t H).rule j (Projection.shift (n • d) z) := by
  apply congrArg (F.block n t H)
  funext i
  change z (i.val + n • (j+d)) = z (n • d + (i.val + n • j))
  rw [smul_add]
  exact congrArg z (by abel)

theorem product_shift (O : Finset Site) (d : Site) (x z : Site → A) :
    (∏ j ∈ O.image (· + d), ((F.update hn t H).rule j z).mass (x j)) =
      ∏ j ∈ O, ((F.update hn t H).rule j (Projection.shift (n • d) z)).mass
        (Projection.shift d x j) := by
  rw [Finset.prod_image (fun _ _ _ _ he => add_right_cancel he)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [update_shift,show Projection.shift d x j = x (j+d) from congrArg x (add_comm _ _)]

end Formula

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s)

theorem back_shift (hn : 0 < n) (t : ℝ) (i : P.menu.I) (a : P.menu.A)
    (O : Finset Site) (d : Site) (x : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ) :
    W.back hn t i a (O.image (· + d)) x (fun z => f (Projection.shift (n • d) z)) =
      W.back hn t i a O (Projection.shift d x) f := by
  let F := P.menu.rule i
  let T := F.update hn t P.menu.mark
  let L := fun z => ∏ j ∈ O, (T.rule j z).mass (Projection.shift d x j)
  have hm := W.array_mean_shift (F.inputs_shift hn t P.menu.mark O d) a
  have hp (z : Site → P.menu.A) :
      (∏ j ∈ O.image (· + d), (T.rule j z).mass (x j)) = L (Projection.shift (n • d) z) :=
    F.product_shift hn t P.menu.mark O d x z
  unfold back
  dsimp only
  rw [Law.observed,Law.observed,Law.tilt_mean,Law.tilt_mean]
  change ((W.array (T.inputs (O.image (· + d)))).law ν.val).mean (fun z =>
      (∏ j ∈ O.image (· + d), (T.rule j (Update.fill _ a z)).mass (x j)) *
        f (Projection.shift (n • d) (Update.fill _ a z))) /
    ((W.array (T.inputs (O.image (· + d)))).law ν.val).mean (fun z =>
      ∏ j ∈ O.image (· + d), (T.rule j (Update.fill _ a z)).mass (x j)) = _
  simp_rw [hp]
  exact congrArg₂ (· / ·) (hm (fun z => L z * f z)) (hm L)

end Allowed
end UniqueCFT.Report
end
