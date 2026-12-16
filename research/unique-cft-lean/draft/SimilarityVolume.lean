import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory
#synth Measure.IsAddHaarMeasure (volume : Measure ℝ)
#synth Measure.IsAddHaarMeasure (volume : Measure (Fin 3 → ℝ))
#synth Measure.IsAddHaarMeasure (volume : Measure (Point 2))
#synth Measure.IsAddHaarMeasure (volume : Measure (Fin 4 → Fin 3 → ℝ))
#synth Measure.IsAddHaarMeasure (volume : Measure (Config 2 4))
#synth MeasurableAdd (Point 2)
#synth Measure.IsAddRightInvariant (volume : Measure (Point 2))
#synth Measure.IsAddRightInvariant (volume : Measure (Config 2 4))
#synth SigmaFinite (volume : Measure (Point 2))
#check Measure.pi.isAddHaarMeasure
#check MeasureTheory.isAddHaarMeasure_volume_pi
example (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) := by
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
