import Subtail.ExplicitTopDecision

open Subtail.ExplicitTopDecision

-- Every test calls the exported Boolean, including both consistency checks.
#guard entailsCheck ([] : Input 0) .bot .top
#guard !entailsCheck ([] : Input 0) .top (.prod .top .top)
#guard !entailsCheck ([] : Input 0) (.prod .bot .bot) .bot

def x : Expr 2 := .var 0
def y : Expr 2 := .var 1

#guard !entailsCheck [] .top x
#guard entailsCheck [(x,y)] x y
#guard !entailsCheck [(x,y)] y x
#guard entailsCheck [(x,y)] (.prod x .bot) (.prod y .bot)
#guard entailsCheck [(.top,x), (x,.prod y y)] .top .bot
#guard entailsCheck [(.prod y y,x), (x,.bot)] .top .bot
#guard !entailsCheck [(.prod x .bot,x)] x .bot
