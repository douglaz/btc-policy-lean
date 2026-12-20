prelude
import Init.Data.Nat.Basic

/-! The node-local timing defaults the documents publish. A configuration that omits either
setting reads it here, so the figure and the rule that uses it move together. -/

namespace S25.Figures

/-! ## Node-local timing defaults -/

abbrev defaultCombineSlack : Nat := 180
abbrev defaultDeliveryHorizon : Nat := 60

/-- The whole seconds of `(T + horizon, T + slack]`, the interval an export may fall in. -/
def exportWindow (horizon slack : Nat) : Nat := slack - horizon

def defaultExportWindow : Nat := exportWindow defaultDeliveryHorizon defaultCombineSlack

/-- At the defaults the horizon ends before the slack does. -/
theorem defaultWindowOpen : defaultDeliveryHorizon < defaultCombineSlack := by decide

end S25.Figures
