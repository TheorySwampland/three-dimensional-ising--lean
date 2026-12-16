module

public import UniqueCFT.Lattice.Report.Arc.Wide.Column
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The visible term is sampled on one sublattice. Only the site
at the origin can change its selected coarse score. At all other
sites one of finitely many uniform envelopes applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Filter
open Radial (Weight Space Step)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct Topology

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight}

section
variable [Fintype Y] {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

theorem visible_shift (j : ℕ) (x e : Site → Y) (g : Response.Block.Table n Y → Y → A)
    (i : Site) :
    visible w a q T j x e g i =
      shiftMean w a q T j x e i (scoreCylinder g 0 (x i)) := by
  rw [visible,shiftMean,scoreCylinder_shift]

theorem visible_bound (x e : Site → Y) (g : Response.Block.Table n Y → Y → A)
    (l : A →ₗ[ℝ] ℝ) (he : ∀ y, Envelope w a q T x e (scoreCylinder g 0 y)) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ j i, i ∈ box j → i ≠ 0 →
      |l (visible w a q T j x e g i - visible w a q T j (Function.update x 0 a) e g i)| ≤ b i := by
  choose r hr h using fun y => he y l
  refine ⟨fun i => ∑ y, r y i,summable_sum fun y _ => hr y,fun j i hi hn => ?_⟩
  have ht := (mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_add_right _ 2)
  rw [visible_shift,visible_shift,Function.update_of_ne hn]
  exact (h (x i) j i ht).trans (Finset.single_le_sum (f := fun y => r y i)
    (fun y _ => (abs_nonneg _).trans (h y j i ht)) (Finset.mem_univ _))

theorem score_origin (R : Module.End A (Local A Y)) (g : Response.Block.Table n Y → Y → A)
    (x : Site → Y) (i : Site) :
    eval x (scoreInsertion g R i (unit A Y)) = eval x (R (scoreCylinder g i (x i))) := by
  rw [eval_scoreInsertion]
  have he : prod A Y (unit A Y) (scoreCylinder g i (x i)) = scoreCylinder g i (x i) :=
    eval_ext fun z => by rw [eval_prod,eval_unit,one_mul]
  rw [he]

end

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {a : P.menu.A} (D : Step P n w a) {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}
    (hu : Resampling.realPart B q ∈ D.inputs) (ht : T.Matches D q)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)

include D hu ht hc ho

theorem visible_limit (x e : Site → P.menu.A)
    (g : Response.Block.Table n P.menu.A → P.menu.A → A) (l : A →ₗ[ℝ] ℝ) (i : Site) :
    Tendsto (fun j => l (visible w a q T j x e g i -
      visible w a q T j (Function.update x 0 a) e g i)) atTop
        (𝓝 (column a x l (scoreInsertion g (Posterior.reverse w a q T) 0
          (unit A P.menu.A)) i)) := by
  have hr := (Posterior.solved D hu ht hc.compatible ho).shift hc ho
  simp only [visible,column_eq,map_sub,scoreInsertion_shift g _ hr,score_origin]
  exact (limit D hu ht hc.compatible ho _ _ _ _).sub (limit D hu ht hc.compatible ho _ _ _ _)

theorem visible_sum (x e : Site → P.menu.A)
    (g : Response.Block.Table n P.menu.A → P.menu.A → A) (l : A →ₗ[ℝ] ℝ) :
    Converges (column a x l (scoreInsertion g (Posterior.reverse w a q T) 0
      (unit A P.menu.A)))
      (fun j => l (∑ i ∈ box j, (visible w a q T j x e g i -
        visible w a q T j (Function.update x 0 a) e g i))) := by
  obtain ⟨b,hb,hm⟩ := visible_bound x e g l (fun _ => uniform D hu ht hc ho x e _)
  simp only [map_sum]
  exact moving box (fun i => (eventually_ge_atTop (latticeRadius i)).mono
    (fun _ hj => mem_box_iff_latticeRadius_le.mpr hj))
    (visible_limit D hu ht hc ho x e g l) hb hm

theorem direction_limit (x e : Site → P.menu.A) (V : Local A P.menu.A)
    (g : Response.Block.Table n P.menu.A → P.menu.A → A) (l : A →ₗ[ℝ] ℝ) :
    let R := Posterior.reverse w a q T
    Converges (column a x l (transported n R V (scoreInsertion g R 0 (unit A P.menu.A))))
      (fun j => l (direction w a q T V g x e j)) := by
  intro R
  have h := (hidden_sum D hu ht hc ho x e V l).add (visible_sum D hu ht hc ho x e g l)
  have he (F H : Local A P.menu.A) :
      column a x l (F+H) = fun i => column a x l F i + column a x l H i := by
    funext i
    simp only [column_eq,map_add,add_sub_add_comm,map_sub]
  rw [transported,he]
  simp only [direction,map_add]
  exact h

end UniqueCFT.Report.Arc.Wide
end
