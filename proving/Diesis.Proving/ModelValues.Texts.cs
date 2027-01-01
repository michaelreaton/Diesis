// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Proving;

/// <remarks>
/// A text is null or an array of characters. What is asked about a character is asked about that array, so nothing has to be said twice. The rules are among those that
/// <c>CompiledCodeRuleTests</c> has proved.
/// </remarks>
internal sealed partial class ModelValues
{
    /// <summary>A text that stands in the code, or null.</summary>
    public ModelValue Characters(string? text) => Text(ModelType.Characters, text);

    public ModelValue IsNull(ModelValue text)
    {
        Require(text.Type == ModelType.Characters);
        return text.Operation switch
        {
            ModelOperation.Text => Bool(text.Name is null),
            ModelOperation.TextOf => False,
            _ => Make(ModelOperation.IsNull, ModelType.Bool, 0, text),
        };
    }

    /// <summary>The characters of a text. The caller has made sure that it is not null.</summary>
    public ModelValue Units(ModelValue text)
    {
        Require(text.Type == ModelType.Characters);
        return text.Operation == ModelOperation.TextOf ? text.Arguments[0] : Make(ModelOperation.Units, ModelType.ArrayOf(ModelType.Bits16), 0, text);
    }

    public ModelValue TextOf(ModelValue units)
    {
        Require(units.Type == ModelType.ArrayOf(ModelType.Bits16));
        if (units is { Operation: ModelOperation.Units, Arguments: [{ Operation: ModelOperation.Text, Name: not null } text] }) return text;
        return Make(ModelOperation.TextOf, ModelType.Characters, 0, units);
    }

    private ModelValue EqualTexts(ModelValue a, ModelValue b)
    {
        // Two that stand in the code are one value when they have the same letters.
        if (a.Operation == ModelOperation.Text && b.Operation == ModelOperation.Text) return False;
        if (a.Operation == ModelOperation.Text) (a, b) = (b, a);
        // The question for null has one form, whether the code asks with == or with a call.
        return b is { Operation: ModelOperation.Text, Name: null } ? IsNull(a) : Make(ModelOperation.Equal, ModelType.Bool, 0, a, b);
    }
}
