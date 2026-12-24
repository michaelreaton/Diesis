// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Kernel;

/// <summary>
/// The checker itself failed. This is a defect in Diesis and no verdict on the file: please report it.
/// </summary>
public sealed class CheckerFaultException : Exception
{
    /// <summary>Creates the exception.</summary>
    public CheckerFaultException()
    {
    }

    /// <summary>Creates the exception with a message.</summary>
    public CheckerFaultException(string message) : base(message)
    {
    }

    /// <summary>Creates the exception with a message and what caused it.</summary>
    public CheckerFaultException(string message, Exception innerException) : base(message, innerException)
    {
    }
}
