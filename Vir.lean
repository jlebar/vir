import Vir.Ty
import Vir.Ids
import Vir.InstrCore
import Vir.ValidationCtx
import Vir.InstrClass
import Vir.Instrs
import Vir.Instr
import Vir.Const
import Vir.Val
import Vir.Block
import Vir.Function
import Vir.FixedPoint
import Vir.FixedPoint.FiniteMeasure
import Vir.DomTree
import Vir.InstrDomTree
import Vir.Validation

/-!
# `Vir`

This is the top-level library module. Importing `Vir` brings in the core IR
syntax, value tables, and validation predicates.
-/
