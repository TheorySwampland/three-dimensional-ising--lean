module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Moment.Basic
import UniqueCFT.Field.GNS.Word

/-! Split a finite magnetic vacuum moment around its marked test, keeping
the prefix and the suffix in their original order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Moment

open QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Λ : Type*}
    {Y : JointField 2 H Λ} {σ : Λ} {Δ : ℝ} {k : Fin 10} {Q : Module.End ℂ Y.domain}
    {h₀ : Current.Time} {η₀ : Current.Space}

private def op (Y : JointField 2 H Λ) (σ : Λ) (f : RealTest) : Module.End ℂ Y.domain :=
  Y.act σ (JointField.complexify f)

private theorem scalar_update (Y : JointField 2 H Λ) (σ : Λ)
    {n : ℕ} (p : Fin n → RealTest) (i : Fin n) (d : RealTest) :
    Y.scalarVector σ (List.ofFn (Function.update p i d)) =
      ((List.ofFn (Function.update (op Y σ ∘ p) i (op Y σ d))).prod Y.vacuum).val := by
  rw [← Function.comp_update, JointField.scalarVector, JointField.vector, JointField.word,
    List.map_ofFn, List.map_ofFn]
  rfl

private theorem cut (Y : JointField 2 H Λ) (σ : Λ) (u v : List RealTest) (f : RealTest)
    (i : Fin (u ++ f :: v).length) (hi : i.val = u.length) (B : Module.End ℂ Y.domain) :
    (List.ofFn (Function.update (op Y σ ∘ (u ++ f :: v).get) i B)).prod =
      Y.word (magneticList σ u) * (B * Y.word (magneticList σ v)) := by
  rw [← GNS.cut_update]
  simp only [GNS.leftWord, GNS.rightWord, List.reverse_reverse, Fin.val_castSucc, Fin.val_succ,
    hi, ← List.map_ofFn, List.ofFn_get, ← List.map_take, ← List.map_drop, List.take_left,
    List.drop_add_one_eq_tail_drop, List.drop_left, List.prod_append,
    List.prod_cons, JointField.word, magneticList, List.map_map]
  rfl

/-- The position of the marked test is determined by the prefix length,
so repeated occurrences of the same test cause no ambiguity. -/
theorem Holds.vacuum (hM : Holds Y σ Δ k Q h₀ η₀) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (d : RealTest)
    (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f x - fderiv ℝ f x (Ward.velocity k x))
    (hw : Current.Admissible (tsupport ⇑f) h₀ η₀)
    (u v : List RealTest) (hu : ∀ g ∈ u, HasCompactSupport ⇑g)
    (hv : ∀ g ∈ v, HasCompactSupport ⇑g) :
    ⟪Y.vacuum.val, (Y.word (magneticList σ u) (variation Q (Y.act σ (JointField.complexify f))
      (Y.word (magneticList σ v) Y.vacuum))).val⟫_ℂ =
    ⟪Y.vacuum.val, (Y.word (magneticList σ u) (Y.act σ (JointField.complexify d)
      (Y.word (magneticList σ v) Y.vacuum))).val⟫_ℂ := by
  let w := u ++ f :: v
  let i : Fin w.length := ⟨u.length, by simp [w]⟩
  have hi : w.get i = f := by
    simp [w, i, List.getElem_append_right]
  have hc : IsCompactFamily w.get := by
    intro j
    have hj : w.get j ∈ u ++ f :: v := List.get_mem w j
    rcases List.mem_append.mp hj with h | h
    · exact hu _ h
    rcases List.mem_cons.mp h with h | h
    · rwa [h]
    exact hv _ h
  have he := hM _ w.get hc i d (by rw [hi]; exact hd) (by rw [hi]; exact hw)
  change ⟪Y.vacuum.val, ((List.ofFn (Function.update (op Y σ ∘ w.get) i
    (variation Q (op Y σ (w.get i))))).prod Y.vacuum).val⟫_ℂ = _ at he
  rw [hi, scalar_update, cut Y σ u v f i rfl, cut Y σ u v f i rfl] at he
  exact he

#check @Holds.vacuum
#print axioms Holds.vacuum

end StressTensor.IsingIII.WardCharge.Observable.Local.Moment
end
